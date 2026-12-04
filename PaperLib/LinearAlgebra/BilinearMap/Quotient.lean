module

public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Quotient descent, kernels, and separation criteria for bilinear and sesquilinear maps

Given submodules `M' ≤ f.ker` and `N' ≤ f.flip.ker` of a sesquilinear pairing
`f : M →ₛₗ[ρ] N →ₛₗ[σ] P`, Mathlib's `LinearMap.liftQ₂` descends `f` to a pairing on
`(M ⧸ M') × (N ⧸ N')`. This module establishes the uniqueness characterization and `LinearMap.flip`
compatibility of `LinearMap.liftQ₂`, computes the left and right kernels of the descended pairing
in terms of the quotient projections `Submodule.mkQ`, characterizes left separation, right
separation, and nondegeneracy of the quotient pairing by `M' = f.ker` and `N' = f.flip.ker`, and
proves that reflexivity, symmetry, and alternativity descend to quotients under
`LinearMap.IsRefl.liftQ₂`.

## Main declarations

* `LinearMap.eq_liftQ₂_iff`, `LinearMap.liftQ₂_unique`: uniqueness characterization of
  `LinearMap.liftQ₂` by values on quotient class pairs.
* `LinearMap.flip_liftQ₂`: compatibility of `LinearMap.liftQ₂` with `LinearMap.flip`.
* `LinearMap.liftQ₂_mk_eq_zero_iff`, `LinearMap.flip_liftQ₂_mk_eq_zero_iff`,
  `LinearMap.mk_mem_ker_liftQ₂_iff`, `LinearMap.mk_mem_ker_flip_liftQ₂_iff`,
  `LinearMap.ker_liftQ₂`, `LinearMap.ker_flip_liftQ₂`: left and right kernels of
  `LinearMap.liftQ₂`.
* `LinearMap.separatingLeft_liftQ₂_iff`, `LinearMap.separatingRight_liftQ₂_iff`,
  `LinearMap.nondegenerate_liftQ₂_iff`: exact submodule-equality criteria for left separation,
  right separation, and nondegeneracy on quotients.
* `LinearMap.IsRefl.isRefl_liftQ₂`, `LinearMap.IsRefl.nondegenerate_liftQ₂_iff`,
  `LinearMap.IsSymm.isSymm_liftQ₂`, `LinearMap.isRefl_of_flip_eq`,
  `LinearMap.flip_isRefl_liftQ₂_of_flip_eq`, `LinearMap.IsAlt.isAlt_liftQ₂`: inheritance of
  reflexivity, nondegeneracy, symmetry, flip invariance, and alternativity under
  `LinearMap.IsRefl.liftQ₂`.
* `LinearMap.exists_symm_not_nondegenerate_nontrivial_liftQ₂`,
  `LinearMap.exists_symm_not_nondegenerate_liftQ₂_bot`: active positive and negative non-vacuity
  witnesses on `ℤ × ℤ` comparing descent along `B.ker` vs. the proper subkernel `⊥ < B.ker`.
-/

@[expose] public section

namespace LinearMap

section FlipRefl

variable {R₁ R M P : Type*} [CommSemiring R₁] [CommSemiring R]
  [AddCommMonoid M] [Module R₁ M] [AddCommMonoid P] [Module R P] {I : R₁ →+* R}

/-- A sesquilinear map `f : M →ₛₗ[I] M →ₛₗ[I] P` equal to its flip is reflexive. -/
theorem isRefl_of_flip_eq {f : M →ₛₗ[I] M →ₛₗ[I] P} (hf_flip : f.flip = f) : f.IsRefl :=
  fun _ _ hxy ↦ by rwa [← flip_apply, hf_flip]

end FlipRefl

section Asymmetric

variable {R R₂ S S₂ M N P : Type*} [Ring R] [Ring R₂] [Ring S] [Ring S₂]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module S N]
  [Module R₂ P] [Module S₂ P] [SMulCommClass R₂ S₂ P] {ρ : R →+* R₂} {σ : S →+* S₂}

attribute [local instance] SMulCommClass.symm

/-- A sesquilinear pairing `g` on `(M ⧸ M') × (N ⧸ N')` equals `f.liftQ₂ M' N' hM' hN'` if and
only if it agrees with `f` on every pair of quotient classes. -/
theorem eq_liftQ₂_iff {M' : Submodule R M} {N' : Submodule S N}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} {hM' : M' ≤ f.ker} {hN' : N' ≤ f.flip.ker}
    {g : M ⧸ M' →ₛₗ[ρ] N ⧸ N' →ₛₗ[σ] P} :
    g = f.liftQ₂ M' N' hM' hN' ↔
      ∀ m n, g (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) = f m n := by
  refine ⟨fun h m n ↦ by rw [h, liftQ₂_mk], fun h ↦ ext₂ fun x y ↦ ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H m =>
  induction y using Submodule.Quotient.induction_on with
  | H n =>
    rw [h m n, liftQ₂_mk]

/-- Uniqueness of the descended quotient pairing `LinearMap.liftQ₂`. -/
theorem liftQ₂_unique {M' : Submodule R M} {N' : Submodule S N}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} (hM' : M' ≤ f.ker) (hN' : N' ≤ f.flip.ker)
    {g : M ⧸ M' →ₛₗ[ρ] N ⧸ N' →ₛₗ[σ] P}
    (hg : ∀ m n, g (Submodule.Quotient.mk m) (Submodule.Quotient.mk n) = f m n) :
    g = f.liftQ₂ M' N' hM' hN' :=
  eq_liftQ₂_iff.mpr hg

/-- Flipping `f.liftQ₂ M' N' hM' hN'` coincides with descending `f.flip` to
`(N ⧸ N') × (M ⧸ M')`. -/
theorem flip_liftQ₂ {M' : Submodule R M} {N' : Submodule S N}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} (hM' : M' ≤ f.ker) (hN' : N' ≤ f.flip.ker) :
    (f.liftQ₂ M' N' hM' hN').flip =
      f.flip.liftQ₂ N' M' hN' ((flip_flip f).symm ▸ hM') :=
  liftQ₂_unique hN' ((flip_flip f).symm ▸ hM') fun n m ↦ by
    rw [flip_apply, liftQ₂_mk, flip_apply]

end Asymmetric

section Separation

variable {R₁ R₂ S M N P : Type*} [CommRing R₁] [CommRing R₂] [CommRing S]
  [AddCommGroup M] [Module R₁ M] [AddCommGroup N] [Module R₂ N]
  [AddCommGroup P] [Module S P] {ρ : R₁ →+* S} {σ : R₂ →+* S}

/-- Evaluating `f.liftQ₂ M' N' hM' hN'` at a left quotient class `Submodule.Quotient.mk m` gives
the zero functional on `N ⧸ N'` if and only if `f m = 0`. -/
@[simp]
theorem liftQ₂_mk_eq_zero_iff {M' : Submodule R₁ M} {N' : Submodule R₂ N}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} (hM' : M' ≤ f.ker) (hN' : N' ≤ f.flip.ker) (m : M) :
    f.liftQ₂ M' N' hM' hN' (Submodule.Quotient.mk m) = 0 ↔ f m = 0 := by
  simp only [LinearMap.ext_iff, LinearMap.zero_apply]
  exact ⟨fun h n ↦ by simpa only [liftQ₂_mk] using h (Submodule.Quotient.mk n),
    fun h y ↦ Submodule.Quotient.induction_on _ y fun n ↦ by rw [liftQ₂_mk, h]⟩

/-- Evaluating `(f.liftQ₂ M' N' hM' hN').flip` at a right quotient class
`Submodule.Quotient.mk n` gives the zero functional on `M ⧸ M'` if and only if `f.flip n = 0`. -/
@[simp]
theorem flip_liftQ₂_mk_eq_zero_iff {M' : Submodule R₁ M} {N' : Submodule R₂ N}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} (hM' : M' ≤ f.ker) (hN' : N' ≤ f.flip.ker) (n : N) :
    (f.liftQ₂ M' N' hM' hN').flip (Submodule.Quotient.mk n) = 0 ↔ f.flip n = 0 := by
  rw [flip_liftQ₂, liftQ₂_mk_eq_zero_iff]

/-- A left quotient class `Submodule.Quotient.mk m` lies in the kernel of
`f.liftQ₂ M' N' hM' hN'` if and only if `m ∈ f.ker`. -/
theorem mk_mem_ker_liftQ₂_iff {M' : Submodule R₁ M} {N' : Submodule R₂ N}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} (hM' : M' ≤ f.ker) (hN' : N' ≤ f.flip.ker) (m : M) :
    Submodule.Quotient.mk m ∈ (f.liftQ₂ M' N' hM' hN').ker ↔ m ∈ f.ker := by
  rw [mem_ker, mem_ker, liftQ₂_mk_eq_zero_iff]

/-- A right quotient class `Submodule.Quotient.mk n` lies in the kernel of
`(f.liftQ₂ M' N' hM' hN').flip` if and only if `n ∈ f.flip.ker`. -/
theorem mk_mem_ker_flip_liftQ₂_iff {M' : Submodule R₁ M} {N' : Submodule R₂ N}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} (hM' : M' ≤ f.ker) (hN' : N' ≤ f.flip.ker) (n : N) :
    Submodule.Quotient.mk n ∈ (f.liftQ₂ M' N' hM' hN').flip.ker ↔ n ∈ f.flip.ker := by
  rw [mem_ker, mem_ker, flip_liftQ₂_mk_eq_zero_iff]

/-- The left kernel of `f.liftQ₂ M' N' hM' hN'` is the image of `f.ker` under `M'.mkQ`. -/
theorem ker_liftQ₂ {M' : Submodule R₁ M} {N' : Submodule R₂ N}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} (hM' : M' ≤ f.ker) (hN' : N' ≤ f.flip.ker) :
    (f.liftQ₂ M' N' hM' hN').ker = f.ker.map M'.mkQ := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    rw [mk_mem_ker_liftQ₂_iff, Submodule.mem_map]
    refine ⟨fun hm ↦ ⟨m, hm, rfl⟩, ?_⟩
    rintro ⟨m', hm', hm⟩
    have hsub : m - m' ∈ M' := (Submodule.Quotient.eq M').mp hm.symm
    simpa only [sub_add_cancel] using f.ker.add_mem (hM' hsub) hm'

/-- The right kernel `(f.liftQ₂ M' N' hM' hN').flip.ker` is the image of `f.flip.ker` under
`N'.mkQ`. -/
theorem ker_flip_liftQ₂ {M' : Submodule R₁ M} {N' : Submodule R₂ N}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} (hM' : M' ≤ f.ker) (hN' : N' ≤ f.flip.ker) :
    (f.liftQ₂ M' N' hM' hN').flip.ker = f.flip.ker.map N'.mkQ := by
  rw [flip_liftQ₂, ker_liftQ₂]

/-- The descended pairing `f.liftQ₂ M' N' hM' hN'` is left-separating if and only if
`M' = f.ker`. -/
@[simp]
theorem separatingLeft_liftQ₂_iff {M' : Submodule R₁ M} {N' : Submodule R₂ N}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} (hM' : M' ≤ f.ker) (hN' : N' ≤ f.flip.ker) :
    (f.liftQ₂ M' N' hM' hN').SeparatingLeft ↔ M' = f.ker := by
  rw [separatingLeft_iff_ker_eq_bot, ker_liftQ₂, ← le_bot_iff, Submodule.map_le_iff_le_comap]
  change f.ker ≤ M'.mkQ.ker ↔ M' = f.ker
  rw [Submodule.ker_mkQ]
  exact ⟨fun h ↦ le_antisymm hM' h, fun h ↦ h.ge⟩

/-- The descended pairing `f.liftQ₂ M' N' hM' hN'` is right-separating if and only if
`N' = f.flip.ker`. -/
@[simp]
theorem separatingRight_liftQ₂_iff {M' : Submodule R₁ M} {N' : Submodule R₂ N}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} (hM' : M' ≤ f.ker) (hN' : N' ≤ f.flip.ker) :
    (f.liftQ₂ M' N' hM' hN').SeparatingRight ↔ N' = f.flip.ker := by
  rw [← flip_separatingLeft, flip_liftQ₂, separatingLeft_liftQ₂_iff]

/-- The descended pairing `f.liftQ₂ M' N' hM' hN'` is nondegenerate if and only if
`M' = f.ker` and `N' = f.flip.ker`. -/
theorem nondegenerate_liftQ₂_iff {M' : Submodule R₁ M} {N' : Submodule R₂ N}
    {f : M →ₛₗ[ρ] N →ₛₗ[σ] P} (hM' : M' ≤ f.ker) (hN' : N' ≤ f.flip.ker) :
    (f.liftQ₂ M' N' hM' hN').Nondegenerate ↔ M' = f.ker ∧ N' = f.flip.ker := by
  rw [Nondegenerate, separatingLeft_liftQ₂_iff, separatingRight_liftQ₂_iff]

end Separation

section Reflexive

variable {R S M P : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module S P] {I₁ I₂ : R →+* S}

/-- Quotient descent preserves reflexivity of a sesquilinear map. -/
theorem IsRefl.isRefl_liftQ₂ {f : M →ₛₗ[I₁] M →ₛₗ[I₂] P} {N : Submodule R M}
    (hf : f.IsRefl) (hN : N ≤ f.ker) :
    (hf.liftQ₂ f N hN).IsRefl := by
  intro x y hxy
  induction x using Submodule.Quotient.induction_on with
  | H u =>
  induction y using Submodule.Quotient.induction_on with
  | H v =>
    exact hf u v hxy

/-- For a reflexive sesquilinear map `f`, the descended map `hf.liftQ₂ f N hN` on `M ⧸ N` is
nondegenerate if and only if `N = f.ker`. -/
theorem IsRefl.nondegenerate_liftQ₂_iff {f : M →ₛₗ[I₁] M →ₛₗ[I₂] P} {N : Submodule R M}
    (hf : f.IsRefl) (hN : N ≤ f.ker) :
    (hf.liftQ₂ f N hN).Nondegenerate ↔ N = f.ker := by
  rw [LinearMap.nondegenerate_liftQ₂_iff, hf.ker_flip, and_self]

/-- Quotient descent preserves alternativity of a sesquilinear map. -/
theorem IsAlt.isAlt_liftQ₂ {f : M →ₛₗ[I₁] M →ₛₗ[I₂] P} {N : Submodule R M}
    (hf : f.IsAlt) (hN : N ≤ f.ker) :
    (hf.isRefl.liftQ₂ f N hN).IsAlt := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    exact hf u

end Reflexive

section Symmetric

variable {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] {I : R →+* R}

/-- Quotient descent preserves `I`-symmetry of a sesquilinear form. -/
theorem IsSymm.isSymm_liftQ₂ {f : M →ₛₗ[I] M →ₗ[R] R} {N : Submodule R M}
    (hf : f.IsSymm) (hN : N ≤ f.ker) :
    (hf.isRefl.liftQ₂ f N hN).IsSymm where
  eq x y := by
    induction x using Submodule.Quotient.induction_on with
    | H u =>
    induction y using Submodule.Quotient.induction_on with
    | H v =>
      exact hf.eq u v

/-- If an `R`-bilinear map `f : M →ₗ[R] M →ₗ[R] P` satisfies `f.flip = f`, then its quotient
descent `hf.liftQ₂ f N hN` along any submodule `N ≤ f.ker` also equals its flip. -/
theorem flip_isRefl_liftQ₂_of_flip_eq {f : M →ₗ[R] M →ₗ[R] P} {N : Submodule R M}
    (hf : f.IsRefl) (hN : N ≤ f.ker) (hf_flip : f.flip = f) :
    (hf.liftQ₂ f N hN).flip = hf.liftQ₂ f N hN := by
  refine ext₂ fun x y ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H u =>
  induction y using Submodule.Quotient.induction_on with
  | H v =>
    simpa only [flip_apply, liftQ₂_mk] using congr($hf_flip u v)

end Symmetric

/-- Active non-vacuity witness on `ℤ × ℤ`: the first-coordinate product pairing is symmetric and
degenerate, while its quotient by its kernel is nontrivial and carries a nondegenerate symmetric
descended form. -/
theorem exists_symm_not_nondegenerate_nontrivial_liftQ₂ :
    ∃ (B : LinearMap.BilinForm ℤ (ℤ × ℤ)) (hB : B.IsSymm),
      ¬ B.Nondegenerate ∧ Nontrivial ((ℤ × ℤ) ⧸ B.ker) ∧
        (hB.isRefl.liftQ₂ B B.ker le_rfl).Nondegenerate ∧
        (hB.isRefl.liftQ₂ B B.ker le_rfl).IsSymm := by
  let B : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
    LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ x.1 * y.1)
      (fun x x' y ↦ by dsimp; ring)
      (fun c x y ↦ by dsimp; ring)
      (fun x y y' ↦ by dsimp; ring)
      (fun c x y ↦ by dsimp; ring)
  have hB : B.IsSymm := ⟨fun x y ↦ by simp [B, mul_comm]⟩
  refine ⟨B, hB, ?_, ?_, ?_, hB.isSymm_liftQ₂ le_rfl⟩
  · intro hnd
    have h0 : ((0, 1) : ℤ × ℤ) = 0 := hnd.1 (0, 1) fun y ↦ by simp [B]
    exact absurd (congrArg Prod.snd h0) one_ne_zero
  · refine ⟨⟨Submodule.Quotient.mk (1, 0), 0, ?_⟩⟩
    rw [ne_eq, Submodule.Quotient.mk_eq_zero, mem_ker]
    intro h0
    have h1 : B (1, 0) (1, 0) = 0 := by rw [h0]; rfl
    simp [B] at h1
  · exact (hB.isRefl.nondegenerate_liftQ₂_iff le_rfl).mpr rfl

/-- Negative non-vacuity witness on `ℤ × ℤ`: descending a degenerate symmetric form along the
proper subkernel `⊥ < B.ker` leaves the descended quotient form degenerate. -/
theorem exists_symm_not_nondegenerate_liftQ₂_bot :
    ∃ (B : LinearMap.BilinForm ℤ (ℤ × ℤ)) (hB : B.IsSymm),
      (⊥ : Submodule ℤ (ℤ × ℤ)) < B.ker ∧
        ¬ (hB.isRefl.liftQ₂ B ⊥ bot_le).Nondegenerate := by
  let B : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
    LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ x.1 * y.1)
      (fun x x' y ↦ by dsimp; ring)
      (fun c x y ↦ by dsimp; ring)
      (fun x y y' ↦ by dsimp; ring)
      (fun c x y ↦ by dsimp; ring)
  have hB : B.IsSymm := ⟨fun x y ↦ by simp [B, mul_comm]⟩
  have hmem : ((0, 1) : ℤ × ℤ) ∈ B.ker := by
    rw [mem_ker]
    exact LinearMap.ext fun y ↦ by simp [B]
  refine ⟨B, hB, lt_of_le_of_ne bot_le fun hEq ↦ ?_, fun hnd ↦ ?_⟩
  · rw [← hEq, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.snd hmem)
  · have hbot := (hB.isRefl.nondegenerate_liftQ₂_iff bot_le).mp hnd
    rw [← hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.snd hmem)

end LinearMap
