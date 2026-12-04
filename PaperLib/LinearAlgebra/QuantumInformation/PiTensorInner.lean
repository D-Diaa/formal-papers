module

public import PaperLib.Analysis.InnerProductSpace.PiTensorProduct

/-!
# Subset-Bipartition Unfoldings on Finite Indexed Tensor Products

This module constructs canonical subset-bipartition algebraic and isometric unfoldings on finite
indexed tensor products `⨂[𝕜] i : ι, H i` over `𝕜 = ℝ` or `𝕜 = ℂ` (and over general commutative
semirings at the algebraic level), building on the Hilbert-space structure from
`PaperLib.Analysis.InnerProductSpace.PiTensorProduct` under standard Lean axioms:

- `QuantumInformation.bipartitionForwardMultilinear`,
  `QuantumInformation.bipartitionFiberMultilinear`,
  `QuantumInformation.bipartitionBackwardBilinear`:
  multilinear and bilinear building blocks splitting `ι` across a subset `s : Finset ι`.
- `QuantumInformation.bipartitionLinearEquiv`, `QuantumInformation.bipartitionLinearEquiv_tprod`:
  canonical `𝕜`-linear equivalence
  `(⨂[𝕜] i : ι, H i) ≃ₗ[𝕜] (⨂[𝕜] i : s, H i) ⊗[𝕜] (⨂[𝕜] j : {j // j ∉ s}, H j)`.
- `QuantumInformation.bipartitionEquivIsometry`,
  `QuantumInformation.toLinearEquiv_bipartitionEquivIsometry`,
  `QuantumInformation.bipartitionEquivIsometry_tprod`,
  `QuantumInformation.bipartitionEquivIsometry_symm_tmul`:
  canonical `𝕜`-linear isometric equivalence lifting `QuantumInformation.bipartitionLinearEquiv`
  and its pure-tensor evaluation formulas.

## Main declarations

- `QuantumInformation.bipartitionLinearEquiv`, `QuantumInformation.bipartitionLinearEquiv_tprod`
- `QuantumInformation.bipartitionEquivIsometry`,
  `QuantumInformation.toLinearEquiv_bipartitionEquivIsometry`,
  `QuantumInformation.bipartitionEquivIsometry_tprod`,
  `QuantumInformation.bipartitionEquivIsometry_symm_tmul`
-/

public section

open scoped TensorProduct InnerProductSpace PiTensorProduct

namespace QuantumInformation

/-! ### Canonical subset-bipartition algebraic and isometric unfoldings -/

section BipartitionUnfoldings

private lemma restrict_update_in {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    (s : Finset ι) (x : ∀ i, H i) {k : ι} (hk : k ∈ s) (u : H k) :
    (fun i : s ↦ Function.update x k u i) = Function.update (fun i : s ↦ x i) ⟨k, hk⟩ u := by
  ext ⟨i, hi⟩
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

private lemma restrict_update_out_left {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    (s : Finset ι) (x : ∀ i, H i) {k : ι} (hk : k ∉ s) (u : H k) :
    (fun i : s ↦ Function.update x k u i) = (fun i : s ↦ x i) := by
  ext ⟨i, hi⟩
  exact Function.update_of_ne (fun hik ↦ hk (by dsimp at hik; rw [← hik]; exact hi)) _ _

private lemma restrict_update_in_right {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    (s : Finset ι) (x : ∀ i, H i) {k : ι} (hk : k ∉ s) (u : H k) :
    (fun j : {j // j ∉ s} ↦ Function.update x k u j) =
      Function.update (fun j : {j // j ∉ s} ↦ x j) ⟨k, hk⟩ u := by
  ext ⟨j, hj⟩
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private lemma restrict_update_out_right {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    (s : Finset ι) (x : ∀ i, H i) {k : ι} (hk : k ∈ s) (u : H k) :
    (fun j : {j // j ∉ s} ↦ Function.update x k u j) = (fun j : {j // j ∉ s} ↦ x j) := by
  ext ⟨j, hj⟩
  exact Function.update_of_ne (fun hjk ↦ hj (by dsimp at hjk; rw [hjk]; exact hk)) _ _

private lemma tprod_update_bipartition_left {𝕜 ι : Type*} [CommSemiring 𝕜] [DecidableEq ι]
    (s : Finset ι) [DecidableEq s] {H : ι → Type*} [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)]
    (a : ∀ i : s, H i) (b : ∀ j : {j // j ∉ s}, H j) (i₀ : s) (u : H i₀.1) :
    (⨂ₜ[𝕜] i, if hi : i ∈ s then Function.update a i₀ u ⟨i, hi⟩ else b ⟨i, hi⟩) =
      ⨂ₜ[𝕜] i, Function.update
        (fun i ↦ if hi : i ∈ s then a ⟨i, hi⟩ else b ⟨i, hi⟩) i₀.1 u i := by
  congr 1
  ext i
  by_cases hi : i ∈ s
  · by_cases hii : i = i₀.1
    · subst hii; simp [hi]
    · have hne : (⟨i, hi⟩ : s) ≠ i₀ := fun h ↦ hii (congrArg Subtype.val h)
      simp [hi, hii, hne]
  · have hii : i ≠ i₀.1 := fun h ↦ hi (h ▸ i₀.2)
    simp [hi, hii]

private lemma tprod_update_bipartition_right {𝕜 ι : Type*} [CommSemiring 𝕜] [DecidableEq ι]
    {s : Finset ι} [DecidableEq {j // j ∉ s}] {H : ι → Type*}
    [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)]
    (a : ∀ i : s, H i) (b : ∀ j : {j // j ∉ s}, H j) (j₀ : {j // j ∉ s}) (u : H j₀.1) :
    (⨂ₜ[𝕜] i, if hi : i ∈ s then a ⟨i, hi⟩ else Function.update b j₀ u ⟨i, hi⟩) =
      ⨂ₜ[𝕜] i, Function.update
        (fun i ↦ if hi : i ∈ s then a ⟨i, hi⟩ else b ⟨i, hi⟩) j₀.1 u i := by
  congr 1
  ext i
  by_cases hi : i ∈ s
  · have hij : i ≠ j₀.1 := fun h ↦ j₀.2 (h ▸ hi)
    simp [hi, hij]
  · by_cases hij : i = j₀.1
    · subst hij; simp [hi]
    · have hne : (⟨i, hi⟩ : {j // j ∉ s}) ≠ j₀ := fun h ↦ hij (congrArg Subtype.val h)
      simp [hi, hij, hne]

/-- Multilinear map sending `x : ∀ i, H i` to
`(⨂ₜ[𝕜] i : s, x i) ⊗ₜ[𝕜] (⨂ₜ[𝕜] j : {j // j ∉ s}, x j)`. -/
noncomputable def bipartitionForwardMultilinear {𝕜 ι : Type*} [CommSemiring 𝕜]
    {H : ι → Type*} [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)]
    (s : Finset ι) :
    ((i : ι) → H i) →ₘₗ[𝕜] ((⨂[𝕜] i : s, H i) ⊗[𝕜] (⨂[𝕜] j : {j // j ∉ s}, H j)) where
  toFun x := (⨂ₜ[𝕜] i : s, x i) ⊗ₜ[𝕜] (⨂ₜ[𝕜] j : {j // j ∉ s}, x j)
  map_update_add' x k u v := by
    by_cases hk : k ∈ s
    · rw [restrict_update_in s x hk (u + v), restrict_update_in s x hk u,
        restrict_update_in s x hk v, restrict_update_out_right s x hk (u + v),
        restrict_update_out_right s x hk u, restrict_update_out_right s x hk v,
        MultilinearMap.map_update_add, TensorProduct.add_tmul]
    · rw [restrict_update_in_right s x hk (u + v), restrict_update_in_right s x hk u,
        restrict_update_in_right s x hk v, restrict_update_out_left s x hk (u + v),
        restrict_update_out_left s x hk u, restrict_update_out_left s x hk v,
        MultilinearMap.map_update_add, TensorProduct.tmul_add]
  map_update_smul' x k c u := by
    by_cases hk : k ∈ s
    · rw [restrict_update_in s x hk (c • u), restrict_update_in s x hk u,
        restrict_update_out_right s x hk (c • u), restrict_update_out_right s x hk u,
        MultilinearMap.map_update_smul, TensorProduct.smul_tmul']
    · rw [restrict_update_in_right s x hk (c • u), restrict_update_in_right s x hk u,
        restrict_update_out_left s x hk (c • u), restrict_update_out_left s x hk u,
        MultilinearMap.map_update_smul, TensorProduct.tmul_smul]

/-- Fiber multilinear map on `{j // j ∉ s}` used in
`QuantumInformation.bipartitionBackwardBilinear`. -/
noncomputable def bipartitionFiberMultilinear {𝕜 ι : Type*} [CommSemiring 𝕜]
    [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)]
    (s : Finset ι) (a : ∀ i : s, H i) :
    ((j : {j // j ∉ s}) → H j) →ₘₗ[𝕜] (⨂[𝕜] i : ι, H i) where
  toFun b := ⨂ₜ[𝕜] i, if hi : i ∈ s then a ⟨i, hi⟩ else b ⟨i, hi⟩
  map_update_add' b j₀ u v := by
    rw [tprod_update_bipartition_right a b j₀ (u + v), MultilinearMap.map_update_add,
      ← tprod_update_bipartition_right a b j₀ u, ← tprod_update_bipartition_right a b j₀ v]
  map_update_smul' b j₀ c u := by
    rw [tprod_update_bipartition_right a b j₀ (c • u), MultilinearMap.map_update_smul,
      ← tprod_update_bipartition_right a b j₀ u]

/-- Bilinear map sending `(⨂ₜ[𝕜] i : s, a i)` and `(⨂ₜ[𝕜] j : {j // j ∉ s}, b j)` to
`⨂ₜ[𝕜] i, if hi : i ∈ s then a ⟨i, hi⟩ else b ⟨i, hi⟩`. -/
noncomputable def bipartitionBackwardBilinear {𝕜 ι : Type*} [CommSemiring 𝕜]
    [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)]
    (s : Finset ι) :
    (⨂[𝕜] i : s, H i) →ₗ[𝕜] (⨂[𝕜] j : {j // j ∉ s}, H j) →ₗ[𝕜] (⨂[𝕜] i : ι, H i) :=
  PiTensorProduct.lift
    { toFun := fun a ↦ PiTensorProduct.lift (bipartitionFiberMultilinear s a)
      map_update_add' := fun a i₀ u v ↦ by
        refine PiTensorProduct.ext (MultilinearMap.ext fun b ↦ ?_)
        change PiTensorProduct.lift (bipartitionFiberMultilinear s (Function.update a i₀ (u + v)))
            (⨂ₜ[𝕜] j, b j) =
          PiTensorProduct.lift (bipartitionFiberMultilinear s (Function.update a i₀ u))
            (⨂ₜ[𝕜] j, b j) +
          PiTensorProduct.lift (bipartitionFiberMultilinear s (Function.update a i₀ v))
            (⨂ₜ[𝕜] j, b j)
        rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
        change (⨂ₜ[𝕜] i, if hi : i ∈ s then Function.update a i₀ (u + v) ⟨i, hi⟩ else b ⟨i, hi⟩) =
          (⨂ₜ[𝕜] i, if hi : i ∈ s then Function.update a i₀ u ⟨i, hi⟩ else b ⟨i, hi⟩) +
          (⨂ₜ[𝕜] i, if hi : i ∈ s then Function.update a i₀ v ⟨i, hi⟩ else b ⟨i, hi⟩)
        rw [tprod_update_bipartition_left s a b i₀ (u + v), MultilinearMap.map_update_add,
          ← tprod_update_bipartition_left s a b i₀ u,
          ← tprod_update_bipartition_left s a b i₀ v]
      map_update_smul' := fun a i₀ c u ↦ by
        refine PiTensorProduct.ext (MultilinearMap.ext fun b ↦ ?_)
        change PiTensorProduct.lift (bipartitionFiberMultilinear s (Function.update a i₀ (c • u)))
            (⨂ₜ[𝕜] j, b j) =
          c • PiTensorProduct.lift (bipartitionFiberMultilinear s (Function.update a i₀ u))
            (⨂ₜ[𝕜] j, b j)
        rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
        change (⨂ₜ[𝕜] i, if hi : i ∈ s then Function.update a i₀ (c • u) ⟨i, hi⟩ else b ⟨i, hi⟩) =
          c • (⨂ₜ[𝕜] i, if hi : i ∈ s then Function.update a i₀ u ⟨i, hi⟩ else b ⟨i, hi⟩)
        rw [tprod_update_bipartition_left s a b i₀ (c • u), MultilinearMap.map_update_smul,
          RingHom.id_apply, ← tprod_update_bipartition_left s a b i₀ u] }

/-- Canonical `𝕜`-linear equivalence splitting `⨂[𝕜] i : ι, H i` across `s : Finset ι` into
`(⨂[𝕜] i : s, H i) ⊗[𝕜] (⨂[𝕜] j : {j // j ∉ s}, H j)`. -/
noncomputable def bipartitionLinearEquiv (𝕜 : Type*) {ι : Type*} [CommSemiring 𝕜]
    (H : ι → Type*) [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)] (s : Finset ι) :
    (⨂[𝕜] i : ι, H i) ≃ₗ[𝕜]
      (⨂[𝕜] i : s, H i) ⊗[𝕜] (⨂[𝕜] j : {j // j ∉ s}, H j) :=
  let _ := Classical.decEq ι
  LinearEquiv.ofLinearMap
    (PiTensorProduct.lift (bipartitionForwardMultilinear s))
    (TensorProduct.lift (bipartitionBackwardBilinear s))
    (by
      refine TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun a ↦
        PiTensorProduct.ext (MultilinearMap.ext fun b ↦ ?_)))
      change (PiTensorProduct.lift (bipartitionForwardMultilinear s))
          ((TensorProduct.lift (bipartitionBackwardBilinear s))
            ((⨂ₜ[𝕜] i : s, a i) ⊗ₜ[𝕜] (⨂ₜ[𝕜] j : {j // j ∉ s}, b j))) =
        (⨂ₜ[𝕜] i : s, a i) ⊗ₜ[𝕜] (⨂ₜ[𝕜] j : {j // j ∉ s}, b j)
      rw [TensorProduct.lift.tmul]
      dsimp [bipartitionBackwardBilinear]
      rw [PiTensorProduct.lift.tprod]
      dsimp
      rw [PiTensorProduct.lift.tprod]
      change (PiTensorProduct.lift (bipartitionForwardMultilinear s))
          (⨂ₜ[𝕜] i, if hi : i ∈ s then a ⟨i, hi⟩ else b ⟨i, hi⟩) = _
      rw [PiTensorProduct.lift.tprod]
      change (⨂ₜ[𝕜] i : s, if hi : i.1 ∈ s then a i else b ⟨i.1, hi⟩) ⊗ₜ[𝕜]
          (⨂ₜ[𝕜] j : {j // j ∉ s}, if hj : j.1 ∈ s then a ⟨j.1, hj⟩ else b j) = _
      congr 1
      · congr 1; ext i; split_ifs with h
        · rfl
        · exact False.elim (h i.2)
      · congr 1; ext j; split_ifs with h
        · exact False.elim (j.2 h)
        · rfl)
    (by
      refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
      change (TensorProduct.lift (bipartitionBackwardBilinear s))
          ((PiTensorProduct.lift (bipartitionForwardMultilinear s)) (⨂ₜ[𝕜] i, x i)) =
        ⨂ₜ[𝕜] i, x i
      rw [PiTensorProduct.lift.tprod]
      change (TensorProduct.lift (bipartitionBackwardBilinear s))
          ((⨂ₜ[𝕜] i : s, x i) ⊗ₜ[𝕜] (⨂ₜ[𝕜] j : {j // j ∉ s}, x j)) = _
      rw [TensorProduct.lift.tmul]
      dsimp [bipartitionBackwardBilinear]
      rw [PiTensorProduct.lift.tprod]
      dsimp
      rw [PiTensorProduct.lift.tprod]
      change (⨂ₜ[𝕜] i, if hi : i ∈ s then x i else x i) = _
      congr 1
      ext i
      split_ifs <;> rfl)

/-- Action of `QuantumInformation.bipartitionLinearEquiv` on a pure tensor. -/
@[simp]
theorem bipartitionLinearEquiv_tprod (𝕜 : Type*) {ι : Type*} [CommSemiring 𝕜]
    (H : ι → Type*) [∀ i, AddCommMonoid (H i)] [∀ i, Module 𝕜 (H i)]
    (s : Finset ι) (x : ∀ i, H i) :
    bipartitionLinearEquiv 𝕜 H s (⨂ₜ[𝕜] i, x i) =
      (⨂ₜ[𝕜] i : s, x i) ⊗ₜ[𝕜] (⨂ₜ[𝕜] j : {j // j ∉ s}, x j) := by
  let _ := Classical.decEq ι
  exact PiTensorProduct.lift.tprod x

/-- Canonical linear isometry equivalence splitting `⨂[𝕜] i : ι, H i` across `s : Finset ι` into
`(⨂[𝕜] i : s, H i) ⊗[𝕜] (⨂[𝕜] j : {j // j ∉ s}, H j)`. -/
noncomputable def bipartitionEquivIsometry (𝕜 : Type*) {ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace 𝕜 (H i)] (s : Finset ι) :
    (⨂[𝕜] i : ι, H i) ≃ₗᵢ[𝕜]
      (⨂[𝕜] i : s, H i) ⊗[𝕜] (⨂[𝕜] j : {j // j ∉ s}, H j) :=
  (bipartitionLinearEquiv 𝕜 H s).isometryOfInner fun X Y ↦ by
    induction X using PiTensorProduct.induction_on with
    | smul_tprod c u =>
      induction Y using PiTensorProduct.induction_on with
      | smul_tprod d v =>
        simp only [map_smul, bipartitionLinearEquiv_tprod, inner_smul_left, inner_smul_right,
          TensorProduct.inner_tmul, PiTensorProduct.inner_tprod]
        congr 2
        convert Fintype.prod_subtype_mul_prod_subtype (· ∈ s) fun i ↦ ⟪u i, v i⟫_𝕜
      | add Y₁ Y₂ hy₁ hy₂ =>
        rw [map_add, inner_add_right, inner_add_right, hy₁, hy₂]
    | add X₁ X₂ hx₁ hx₂ =>
      rw [map_add, inner_add_left, inner_add_left, hx₁, hx₂]

/-- Underlying linear equivalence of `QuantumInformation.bipartitionEquivIsometry`. -/
@[simp]
theorem toLinearEquiv_bipartitionEquivIsometry (𝕜 : Type*) {ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace 𝕜 (H i)] (s : Finset ι) :
    (bipartitionEquivIsometry 𝕜 H s).toLinearEquiv = bipartitionLinearEquiv 𝕜 H s := by
  ext z
  rfl

/-- Action of `QuantumInformation.bipartitionEquivIsometry` on a pure tensor `⨂ₜ[𝕜] i, x i`. -/
@[simp, grind =]
theorem bipartitionEquivIsometry_tprod (𝕜 : Type*) {ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace 𝕜 (H i)] (s : Finset ι) (x : ∀ i, H i) :
    bipartitionEquivIsometry 𝕜 H s (⨂ₜ[𝕜] i, x i) =
      (⨂ₜ[𝕜] i : s, x i) ⊗ₜ[𝕜] (⨂ₜ[𝕜] j : {j // j ∉ s}, x j) :=
  bipartitionLinearEquiv_tprod 𝕜 H s x

/-- Action of `(QuantumInformation.bipartitionEquivIsometry 𝕜 H s).symm` on a pure tensor pair
`(⨂ₜ[𝕜] i : s, a i) ⊗ₜ[𝕜] (⨂ₜ[𝕜] j : {j // j ∉ s}, b j)`. -/
@[simp, grind =]
theorem bipartitionEquivIsometry_symm_tmul (𝕜 : Type*) {ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace 𝕜 (H i)] (s : Finset ι) (a : ∀ i : s, H i)
    (b : ∀ j : {j // j ∉ s}, H j) :
    (bipartitionEquivIsometry 𝕜 H s).symm
        ((⨂ₜ[𝕜] i : s, a i) ⊗ₜ[𝕜] (⨂ₜ[𝕜] j : {j // j ∉ s}, b j)) =
      ⨂ₜ[𝕜] i, if hi : i ∈ s then a ⟨i, hi⟩ else b ⟨i, hi⟩ := by
  apply (bipartitionEquivIsometry 𝕜 H s).injective
  simp only [LinearIsometryEquiv.apply_symm_apply, bipartitionEquivIsometry_tprod]
  congr 1
  · congr 1
    ext ⟨i, hi⟩
    split_ifs with h
    · rfl
    · exact False.elim (h hi)
  · congr 1
    ext ⟨j, hj⟩
    split_ifs with h
    · exact False.elim (hj h)
    · rfl

end BipartitionUnfoldings

end QuantumInformation

end
