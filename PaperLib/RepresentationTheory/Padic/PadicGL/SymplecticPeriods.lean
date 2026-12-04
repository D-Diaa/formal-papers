/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.PadicGLPrimitives

/-!
# Lower-Right Block Embeddings, Schwartz Translations, and Mirabolic Base Cases

Foundational utilities for smooth representation theory of $\mathrm{GL}_r$ over commutative rings
and topological groups, proved unconditionally under standard Lean axioms:

1. **Lower-right block embedding and cyclic-shift conjugation**: `embedLowerRight`,
   `cyclicShiftPerm`, `cyclicShiftUnit`, `cyclicShiftUnit_mul_embedUpperLeft`, and the resulting
   equivalence `repEquivEmbedUpperLeftOfLowerRight` between upper-left and lower-right
   restrictions of a $\mathrm{GL}_{r+1}(R)$-representation.
2. **Left and right translations on locally constant compactly supported functions**:
   `localSchwartzLeftTranslate`, `localSchwartzRightTranslate`, and their commutativity
   `localSchwartzLeftTranslate_rightTranslate_comm`.
3. **Irreducibility transport and $n = 1$ mirabolic base case**:
   `isIrreducible_congr_equiv` and `exists_even_mirabolic_period_one`.

## Main definitions

* `PaperLib.RepresentationTheory.PadicGL.embedLowerRight`: lower-right embedding
  $g \mapsto \mathrm{diag}(1, g)$ from $\mathrm{GL}_r(R)$ into $\mathrm{GL}_{r+1}(R)$.
* `PaperLib.RepresentationTheory.PadicGL.cyclicShiftPerm`,
  `PaperLib.RepresentationTheory.PadicGL.cyclicShiftUnit`: cyclic permutation and permutation
  matrix conjugating $\mathrm{diag}(g, 1)$ to $\mathrm{diag}(1, g)$.
* `PaperLib.RepresentationTheory.PadicGL.repEquivEmbedUpperLeftOfLowerRight`: representation
  equivalence between `π.comp (embedUpperLeft r)` and `π.comp (embedLowerRight r)`.
* `PaperLib.RepresentationTheory.PadicGL.localSchwartzLeftTranslate`,
  `PaperLib.RepresentationTheory.PadicGL.localSchwartzRightTranslate`: left and right translation
  linear maps on `TauCeti.localSchwartz G`.

## Main results

* `PaperLib.RepresentationTheory.PadicGL.cyclicShiftUnit_mul_embedUpperLeft`:
  `cyclicShiftUnit R r * embedUpperLeft r g = embedLowerRight r g * cyclicShiftUnit R r`.
* `PaperLib.RepresentationTheory.PadicGL.localSchwartzLeftTranslate_rightTranslate_comm`:
  left and right Schwartz translations commute.
* `PaperLib.RepresentationTheory.PadicGL.isIrreducible_congr_equiv`: representation equivalence
  preserves irreducibility.
* `PaperLib.RepresentationTheory.PadicGL.exists_even_mirabolic_period_one`: every pair of
  nontrivial $\mathrm{GL}_1(R)$-representations admits a nonzero $Q_1(R)$-invariant bilinear form.

## References

* Daniel Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511609572`.
* Colin J. Bushnell and Guy Henniart, *The Local Langlands Conjecture for $\mathrm{GL}(2)$*,
  Springer-Verlag, 2006, `doi:10.1007/3-540-31511-x`.
* Hervé Jacquet, Ilya I. Piatetski-Shapiro, and Joseph A. Shalika,
  *Rankin-Selberg Convolutions*, Amer. J. Math. 105 (1983), 367–464, `doi:10.2307/2374264`.
-/

public section

open Matrix Finset PaperLib.ZelevinskyLanglands PadicGL
open scoped TensorProduct Pointwise

namespace PaperLib.RepresentationTheory.PadicGL

/-! ### Section 1: Lower-right block embeddings and cyclic-shift conjugation -/

section LowerRight
variable {R : Type*} [CommRing R]

/-- Lower-right block embedding $\mathrm{GL}_r(R) \to \mathrm{GL}_{r+1}(R)$ sending
$g \mapsto \mathrm{diag}(1, g)$. -/
@[expose] def embedLowerRight (r : ℕ) : GL (Fin r) R →* GL (Fin (r + 1)) R :=
  (Equiv.reindexGL (finCongr (add_comm 1 r)) R).toMonoidHom.comp
    ((embedBlockDiag 1 r).comp (MonoidHom.inr (GL (Fin 1) R) (GL (Fin r) R)))

/-- Definitional expansion of `embedLowerRight`. -/
lemma embedLowerRight_def (r : ℕ) (g : GL (Fin r) R) :
    embedLowerRight r g =
      Equiv.reindexGL (finCongr (add_comm 1 r)) R (embedBlockDiag 1 r (1, g)) := rfl

/-- Matrix entries of `embedLowerRight`. -/
@[simp, grind =] lemma embedLowerRight_apply {r : ℕ} (g : GL (Fin r) R) (i j : Fin (r + 1)) :
    (embedLowerRight r g).val i j =
      if hi : i.1 = 0 then if j.1 = 0 then 1 else 0
      else if hj : j.1 = 0 then 0
      else g.val ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ := by
  rw [embedLowerRight_def, Equiv.coe_reindexGL, Matrix.submatrix_apply, embedBlockDiag_apply]
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj]

/-- Cyclic permutation of `Fin (r + 1)` sending `r ↦ 0` and `k ↦ k + 1` for `k < r`. -/
@[expose] def cyclicShiftPerm (r : ℕ) : Equiv.Perm (Fin (r + 1)) where
  toFun i := if h : i.1 < r then ⟨i.1 + 1, by omega⟩ else ⟨0, by omega⟩
  invFun i := if i.1 = 0 then ⟨r, by omega⟩ else ⟨i.1 - 1, by omega⟩
  left_inv i := by
    ext; by_cases h : i.1 < r
    · simp only [h, ↓reduceDIte, show i.1 + 1 ≠ 0 by omega, ↓reduceIte]; omega
    · simp only [h, ↓reduceDIte, ↓reduceIte]; omega
  right_inv i := by
    ext; by_cases h : i.1 = 0
    · simp only [h, ↓reduceIte, lt_irrefl, ↓reduceDIte]
    · simp only [h, ↓reduceIte, show i.1 - 1 < r by omega, ↓reduceDIte]; omega

/-- Forward evaluation of `cyclicShiftPerm`. -/
lemma cyclicShiftPerm_def (r : ℕ) (i : Fin (r + 1)) :
    cyclicShiftPerm r i = if h : i.1 < r then ⟨i.1 + 1, by omega⟩ else ⟨0, by omega⟩ := rfl

/-- Inverse evaluation of `cyclicShiftPerm`. -/
lemma cyclicShiftPerm_symm_def (r : ℕ) (i : Fin (r + 1)) :
    (cyclicShiftPerm r).symm i = if i.1 = 0 then ⟨r, by omega⟩ else ⟨i.1 - 1, by omega⟩ := rfl

/-- Action of `cyclicShiftPerm` on the last index `⟨r, _⟩`. -/
@[simp, grind =] lemma cyclicShiftPerm_last (r : ℕ) :
    cyclicShiftPerm r ⟨r, by omega⟩ = ⟨0, by omega⟩ := by
  simp [cyclicShiftPerm_def]

/-- Action of `(cyclicShiftPerm r).symm` on `0`. -/
@[simp, grind =] lemma cyclicShiftPerm_symm_zero (r : ℕ) :
    (cyclicShiftPerm r).symm 0 = ⟨r, by omega⟩ := by
  simp [cyclicShiftPerm_symm_def]

variable (R) in
/-- Cyclic permutation matrix in $\mathrm{GL}_{r+1}(R)$ conjugating $\mathrm{diag}(g, 1)$ to
$\mathrm{diag}(1, g)$. -/
@[expose] def cyclicShiftUnit (r : ℕ) : GL (Fin (r + 1)) R where
  val := Matrix.of fun i j ↦ if (cyclicShiftPerm r).symm i = j then 1 else 0
  inv := Matrix.of fun i j ↦ if cyclicShiftPerm r i = j then 1 else 0
  val_inv := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single ((cyclicShiftPerm r).symm i)]
    · simp [Matrix.one_apply]
    · exact fun _ _ hk ↦ by simp [Ne.symm hk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  inv_val := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (cyclicShiftPerm r i)]
    · simp [Matrix.one_apply]
    · exact fun _ _ hk ↦ by simp [Ne.symm hk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Underlying matrix of `cyclicShiftUnit`. -/
lemma cyclicShiftUnit_def (r : ℕ) :
    (cyclicShiftUnit R r).val =
      Matrix.of fun i j ↦ if (cyclicShiftPerm r).symm i = j then (1 : R) else 0 := rfl

/-- Matrix entries of `cyclicShiftUnit`. -/
@[simp, grind =] lemma cyclicShiftUnit_val_apply (r : ℕ) (i j : Fin (r + 1)) :
    (cyclicShiftUnit R r).val i j = if (cyclicShiftPerm r).symm i = j then (1 : R) else 0 := rfl

/-- Inverse matrix entries of `cyclicShiftUnit`. -/
@[simp, grind =] lemma cyclicShiftUnit_inv_apply (r : ℕ) (i j : Fin (r + 1)) :
    ((cyclicShiftUnit R r)⁻¹).val i j = if cyclicShiftPerm r i = j then (1 : R) else 0 := rfl

/-- Conjugation by `cyclicShiftUnit R r` intertwines `embedUpperLeft r` and
`embedLowerRight r`. -/
theorem cyclicShiftUnit_mul_embedUpperLeft (r : ℕ) (g : GL (Fin r) R) :
    cyclicShiftUnit R r * embedUpperLeft r g = embedLowerRight r g * cyclicShiftUnit R r := by
  apply Units.ext; ext i j
  change ((cyclicShiftUnit R r).val * (embedUpperLeft r g).val) i j =
    ((embedLowerRight r g).val * (cyclicShiftUnit R r).val) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ((cyclicShiftPerm r).symm i),
    Finset.sum_eq_single (cyclicShiftPerm r j)]
  · simp only [cyclicShiftUnit_val_apply, ↓reduceIte, one_mul, embedUpperLeft_apply,
      embedLowerRight_apply, cyclicShiftPerm_def, cyclicShiftPerm_symm_def]
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 < r
    · simp [hi, hj]
    · simp [hi, show j.1 = r by omega, Fin.ext_iff]
    · simp [hi, hj, show i.1 - 1 < r by omega]
    · simp [hi, show j.1 = r by omega, show i.1 - 1 < r by omega]
  · exact fun _ _ hk ↦ by
      rw [cyclicShiftUnit_val_apply]
      simp [show (cyclicShiftPerm r).symm _ ≠ j from fun h ↦
        hk (by rw [← h, Equiv.apply_symm_apply])]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun _ _ hk ↦ by rw [cyclicShiftUnit_val_apply]; simp [Ne.symm hk]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Equivalence between the upper-left and lower-right $\mathrm{GL}_r(R)$-restrictions of any
representation of $\mathrm{GL}_{r+1}(R)$. -/
@[expose] def repEquivEmbedUpperLeftOfLowerRight {r : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ (GL (Fin (r + 1)) R) V) :
    Representation.Equiv (π.comp (embedUpperLeft r)) (π.comp (embedLowerRight r)) where
  toLinearMap := π (cyclicShiftUnit R r)
  invFun := π (cyclicShiftUnit R r)⁻¹
  left_inv v := by
    change (π (cyclicShiftUnit R r)⁻¹ * π (cyclicShiftUnit R r)) v = v
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  right_inv v := by
    change (π (cyclicShiftUnit R r) * π (cyclicShiftUnit R r)⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  isIntertwining' g := LinearMap.ext fun v ↦ by
    change π (cyclicShiftUnit R r) (π (embedUpperLeft r g) v) =
      π (embedLowerRight r g) (π (cyclicShiftUnit R r) v)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      cyclicShiftUnit_mul_embedUpperLeft]

/-- Underlying linear map of `repEquivEmbedUpperLeftOfLowerRight`. -/
lemma repEquivEmbedUpperLeftOfLowerRight_def {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (r + 1)) R) V) :
    (repEquivEmbedUpperLeftOfLowerRight π).toLinearMap = π (cyclicShiftUnit R r) := rfl

/-- Forward evaluation of `repEquivEmbedUpperLeftOfLowerRight`. -/
@[simp, grind =] lemma repEquivEmbedUpperLeftOfLowerRight_apply {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (r + 1)) R) V) (v : V) :
    repEquivEmbedUpperLeftOfLowerRight π v = π (cyclicShiftUnit R r) v := rfl

/-- Inverse evaluation of `repEquivEmbedUpperLeftOfLowerRight`. -/
@[simp, grind =] lemma repEquivEmbedUpperLeftOfLowerRight_symm_apply {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (r + 1)) R) V) (v : V) :
    (repEquivEmbedUpperLeftOfLowerRight π).symm v = π (cyclicShiftUnit R r)⁻¹ v := rfl

-- Non-vacuity and separation check: for `r ≥ 1`, `cyclicShiftUnit R r` is nontrivial and
-- lies outside the image of `embedLowerRight r`.
example [Nontrivial R] {r : ℕ} (hr : 1 ≤ r) :
    cyclicShiftUnit R r ≠ 1 ∧
      cyclicShiftUnit R r ∉ (embedLowerRight r : GL (Fin r) R →* GL (Fin (r + 1)) R).range := by
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · have h := congrArg (fun x : GL (Fin (r + 1)) R ↦ x.val 0 0) h1
    simp only [cyclicShiftUnit_val_apply, cyclicShiftPerm_symm_def, Fin.val_zero, ↓reduceIte,
      Units.val_one, Matrix.one_apply_eq, Fin.ext_iff, show r ≠ 0 by omega] at h
    exact zero_ne_one h
  · rintro ⟨g, hg⟩
    have h := congrArg (fun x : GL (Fin (r + 1)) R ↦ x.val 0 0) hg
    simp only [embedLowerRight_apply, cyclicShiftUnit_val_apply, cyclicShiftPerm_symm_def,
      Fin.val_zero, ↓reduceDIte, ↓reduceIte, Fin.ext_iff, show r ≠ 0 by omega] at h
    exact one_ne_zero h

end LowerRight

/-! ### Section 2: Left and right Schwartz translations -/

section SchwartzTranslations
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left translation $(L_u f)(g) = f(u^{-1} g)$ on `TauCeti.localSchwartz G`. -/
@[expose] def localSchwartzLeftTranslate (u : G) :
    TauCeti.localSchwartz G →ₗ[ℂ] TauCeti.localSchwartz G where
  toFun f := ⟨fun g ↦ f.1 (u⁻¹ * g),
    TauCeti.localSchwartz_comp_homeomorph f.2 (Homeomorph.mulLeft u⁻¹)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Definitional expansion of `localSchwartzLeftTranslate`. -/
lemma localSchwartzLeftTranslate_def (u : G) (f : TauCeti.localSchwartz G) :
    (localSchwartzLeftTranslate u f : G → ℂ) = fun g ↦ f.1 (u⁻¹ * g) := rfl

/-- Evaluation of `localSchwartzLeftTranslate`. -/
@[simp, grind =] lemma coe_localSchwartzLeftTranslate_apply (u : G)
    (f : TauCeti.localSchwartz G) (g : G) :
    (localSchwartzLeftTranslate u f : G → ℂ) g = f.1 (u⁻¹ * g) := rfl

/-- Right translation $(R_h f)(g) = f(g h)$ on `TauCeti.localSchwartz G`. -/
@[expose] def localSchwartzRightTranslate (h : G) :
    TauCeti.localSchwartz G →ₗ[ℂ] TauCeti.localSchwartz G where
  toFun f := ⟨fun g ↦ f.1 (g * h),
    TauCeti.localSchwartz_comp_homeomorph f.2 (Homeomorph.mulRight h)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Definitional expansion of `localSchwartzRightTranslate`. -/
lemma localSchwartzRightTranslate_def (h : G) (f : TauCeti.localSchwartz G) :
    (localSchwartzRightTranslate h f : G → ℂ) = fun g ↦ f.1 (g * h) := rfl

/-- Evaluation of `localSchwartzRightTranslate`. -/
@[simp, grind =] lemma coe_localSchwartzRightTranslate_apply (h : G)
    (f : TauCeti.localSchwartz G) (g : G) :
    (localSchwartzRightTranslate h f : G → ℂ) g = f.1 (g * h) := rfl

/-- Left and right translations commute on `TauCeti.localSchwartz G`. -/
theorem localSchwartzLeftTranslate_rightTranslate_comm (u h : G)
    (f : TauCeti.localSchwartz G) :
    localSchwartzLeftTranslate u (localSchwartzRightTranslate h f) =
      localSchwartzRightTranslate h (localSchwartzLeftTranslate u f) :=
  Subtype.ext <| funext fun _ ↦ by simp [mul_assoc]

end SchwartzTranslations

/-! ### Section 3: Irreducibility transport and rank-one mirabolic base case -/

section IrreducibilityAndBaseCase

/-- An equivalence of group representations preserves irreducibility. -/
theorem isIrreducible_congr_equiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π₁ : Representation ℂ G V} {π₂ : Representation ℂ G W} (e : π₁.Equiv π₂) :
    π₁.IsIrreducible ↔ π₂.IsIrreducible :=
  OrderIso.isSimpleOrder_iff
    { toFun S := ⟨S.toSubmodule.map e.toLinearMap, fun g _ ↦ by
        rintro ⟨v, hv, rfl⟩
        exact ⟨π₁ g v, S.apply_mem_toSubmodule g hv,
          Representation.IntertwiningMap.isIntertwining π₁ π₂ e.toIntertwiningMap g v⟩⟩
      invFun S := ⟨S.toSubmodule.map e.symm.toLinearMap, fun g _ ↦ by
        rintro ⟨w, hw, rfl⟩
        exact ⟨π₂ g w, S.apply_mem_toSubmodule g hw,
          Representation.IntertwiningMap.isIntertwining π₂ π₁ e.symm.toIntertwiningMap g w⟩⟩
      left_inv S := Subrepresentation.toSubmodule_injective <| by ext v; simp [Submodule.mem_map]
      right_inv S := Subrepresentation.toSubmodule_injective <| by ext w; simp [Submodule.mem_map]
      map_rel_iff' := fun {S₁ S₂} ↦
        ⟨fun hle v hv ↦ by
          obtain ⟨v', hv', heq⟩ := hle ⟨v, hv, rfl⟩; exact (e.injective heq) ▸ hv',
          Submodule.map_mono⟩ }

/-- **Base Case ($n = 1$ even mirabolic period)**: since $Q_1(R) = \{1\}$, any two nonzero
$\mathrm{GL}_1(R)$-representations admit a nonzero $Q_1(R)$-invariant bilinear form. -/
theorem exists_even_mirabolic_period_one {R : Type*} [CommRing R]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [Nontrivial V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [Nontrivial V₂]
    (τ₁ : Representation ℂ (GL (Fin 1) R) V₁) (τ₂ : Representation ℂ (GL (Fin 1) R) V₂) :
    ∃ L : V₁ ⊗[ℂ] V₂ →ₗ[ℂ] ℂ, L ≠ 0 ∧
      ∀ (q : mirabolicSubgroup R 1) (v₁ : V₁) (v₂ : V₂),
        L (τ₁ (antiDiagInvTranspose q.1) v₁ ⊗ₜ[ℂ] τ₂ q.1 v₂) = L (v₁ ⊗ₜ[ℂ] v₂) := by
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V₁); obtain ⟨v₂, hv₂⟩ := exists_ne (0 : V₂)
  obtain ⟨φ₁, hφ₁⟩ := Module.Projective.exists_dual_eq_one ℂ hv₁
  obtain ⟨φ₂, hφ₂⟩ := Module.Projective.exists_dual_eq_one ℂ hv₂
  let B : V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun x y ↦ φ₁ x * φ₂ y)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])
  refine ⟨TensorProduct.lift B, fun h0 ↦ ?_, fun q _ _ ↦ by
    have hq1 : q.1 = 1 := Subgroup.mem_bot.mp (mirabolicSubgroup_one_eq_bot R ▸ q.2)
    simp [hq1]⟩
  have h1 := congrArg (fun f : V₁ ⊗[ℂ] V₂ →ₗ[ℂ] ℂ ↦ f (v₁ ⊗ₜ[ℂ] v₂)) h0
  simp [B, hφ₁, hφ₂] at h1

-- Non-vacuity check for `exists_even_mirabolic_period_one`.
example :
    ∃ L : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ, L ≠ 0 ∧
      ∀ (q : mirabolicSubgroup ℚ 1) (v₁ v₂ : ℂ),
        L ((Representation.trivial ℂ (GL (Fin 1) ℚ) ℂ) (antiDiagInvTranspose q.1) v₁ ⊗ₜ[ℂ]
          (Representation.trivial ℂ (GL (Fin 1) ℚ) ℂ) q.1 v₂) = L (v₁ ⊗ₜ[ℂ] v₂) :=
  exists_even_mirabolic_period_one
    (Representation.trivial ℂ (GL (Fin 1) ℚ) ℂ)
    (Representation.trivial ℂ (GL (Fin 1) ℚ) ℂ)

end IrreducibilityAndBaseCase

end PaperLib.RepresentationTheory.PadicGL
