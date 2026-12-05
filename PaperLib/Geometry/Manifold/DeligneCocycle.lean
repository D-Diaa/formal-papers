module

public import PaperLib.Geometry.Manifold.CartanCalculus
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

import Mathlib.Tactic.Abel

/-!
# Čech–Deligne Differential Two-Cocycles, Gauge Coboundaries, and Bundle Gerbe Curvature

On a smooth manifold `M` equipped with an open cover `U : ι → TopologicalSpace.Opens M` and a
period subgroup `Γ : AddSubgroup ℝ` (such as `2πℤ` for `U(1)` bundle gerbes with connection or `⊥`
for real Čech–de Rham cocycles), this module develops the differential-geometric calculus of
degree-`2` Čech–Deligne cocycles `(B_α, Λ_{αβ}, G_{αβγ})`:

1. **Open-submanifold form and function restrictions**: `DeligneCohomology.restrictGlobal`,
   `DeligneCohomology.restrictOpens`, `DeligneCohomology.restrictFun`, functoriality, commutation
   with exterior differentiation `mextDerivₗ`, and sheaf-separatedness on open covers
   (`DeligneCohomology.eq_of_forall_restrictGlobal_eq`).
2. **Degree-`2` Čech–Deligne cocycles and abelian group structure**:
   `DeligneCohomology.DeligneTwoCocycle`, overlap closure
   `d B_β|_{U_α ⊓ U_β} = d B_α|_{U_α ⊓ U_β}`, cyclic Čech reformulation under skew-symmetry,
   and `AddCommGroup` operations (`0`, `+`, `-`).
3. **Global `3`-form curvature and Bianchi identity**:
   `DeligneCohomology.DeligneTwoCocycle.IsCurvatureOf`, uniqueness on open covers, global
   closedness (`dH = 0`), and characterization of flat cocycles
   (`DeligneCohomology.DeligneTwoCocycle.IsFlat`).
4. **`1`-morphism gauge coboundaries and `2`-morphism gauge-of-gauge transformations**:
   `DeligneCohomology.DeligneOneCoboundary`, `coboundaryCocycle`, `gaugeTransform`, gauge
   invariance of global curvature, `gaugeOfGauge`, and strict vanishing of `gaugeOfGauge`
   coboundaries on the `2`-cocycle data (`(gaugeOfGauge ε).coboundaryCocycle Γ = 0`).

## Main declarations

* `DeligneCohomology.restrictGlobal`, `DeligneCohomology.restrictOpens`,
  `DeligneCohomology.restrictFun`, `DeligneCohomology.eq_of_forall_restrictGlobal_eq`.
* `DeligneCohomology.DeligneTwoCocycle`,
  `DeligneCohomology.DeligneTwoCocycle.mextDerivₗ_B_overlap_eq`,
  `DeligneCohomology.DeligneTwoCocycle.overlap_three_cyclic`,
  `DeligneCohomology.DeligneTwoCocycle.instAddCommGroup`.
* `DeligneCohomology.DeligneTwoCocycle.IsCurvatureOf`,
  `DeligneCohomology.DeligneTwoCocycle.IsCurvatureOf.unique`,
  `DeligneCohomology.DeligneTwoCocycle.IsCurvatureOf.isClosed`,
  `DeligneCohomology.DeligneTwoCocycle.IsFlat`.
* `DeligneCohomology.DeligneOneCoboundary`,
  `DeligneCohomology.DeligneOneCoboundary.coboundaryCocycle`,
  `DeligneCohomology.DeligneTwoCocycle.gaugeTransform`,
  `DeligneCohomology.DeligneTwoCocycle.isCurvatureOf_gaugeTransform_iff`,
  `DeligneCohomology.DeligneOneCoboundary.gaugeOfGauge`,
  `DeligneCohomology.DeligneOneCoboundary.coboundaryCocycle_gaugeOfGauge`.
-/

public section

noncomputable section

open Bundle Manifold TopologicalSpace TauCeti
open scoped ContDiff Manifold Topology

namespace DeligneCohomology

/-! ### Overlap inclusion inequalities on `Opens M` -/

section OverlapInequalities

variable {M : Type*} [TopologicalSpace M]

/-- Inclusion `U ⊓ V ⊓ W ≤ U ⊓ V` of a triple overlap into the first double overlap. -/
theorem le_overlap₁₂ (U V W : Opens M) : U ⊓ V ⊓ W ≤ U ⊓ V := inf_le_left

/-- Inclusion `U ⊓ V ⊓ W ≤ U ⊓ W` of a triple overlap into the outer double overlap. -/
theorem le_overlap₁₃ (U V W : Opens M) : U ⊓ V ⊓ W ≤ U ⊓ W :=
  inf_le_inf_right W inf_le_left

/-- Inclusion `U ⊓ V ⊓ W ≤ V ⊓ W` of a triple overlap into the second double overlap. -/
theorem le_overlap₂₃ (U V W : Opens M) : U ⊓ V ⊓ W ≤ V ⊓ W :=
  inf_le_inf_right W inf_le_right

/-- Inclusion `U₁ ⊓ U₂ ⊓ U₃ ⊓ U₄ ≤ U₁ ⊓ U₂ ⊓ U₃` omitting the fourth open set. -/
theorem le_triple₁₂₃ (U₁ U₂ U₃ U₄ : Opens M) : U₁ ⊓ U₂ ⊓ U₃ ⊓ U₄ ≤ U₁ ⊓ U₂ ⊓ U₃ :=
  inf_le_left

/-- Inclusion `U₁ ⊓ U₂ ⊓ U₃ ⊓ U₄ ≤ U₁ ⊓ U₂ ⊓ U₄` omitting the third open set. -/
theorem le_triple₁₂₄ (U₁ U₂ U₃ U₄ : Opens M) : U₁ ⊓ U₂ ⊓ U₃ ⊓ U₄ ≤ U₁ ⊓ U₂ ⊓ U₄ :=
  inf_le_inf_right U₄ inf_le_left

/-- Inclusion `U₁ ⊓ U₂ ⊓ U₃ ⊓ U₄ ≤ U₁ ⊓ U₃ ⊓ U₄` omitting the second open set. -/
theorem le_triple₁₃₄ (U₁ U₂ U₃ U₄ : Opens M) : U₁ ⊓ U₂ ⊓ U₃ ⊓ U₄ ≤ U₁ ⊓ U₃ ⊓ U₄ :=
  inf_le_inf_right U₄ (inf_le_inf_right U₃ inf_le_left)

/-- Inclusion `U₁ ⊓ U₂ ⊓ U₃ ⊓ U₄ ≤ U₂ ⊓ U₃ ⊓ U₄` omitting the first open set. -/
theorem le_triple₂₃₄ (U₁ U₂ U₃ U₄ : Opens M) : U₁ ⊓ U₂ ⊓ U₃ ⊓ U₄ ≤ U₂ ⊓ U₃ ⊓ U₄ :=
  inf_le_inf_right U₄ (inf_le_inf_right U₃ inf_le_right)

end OverlapInequalities

/-! ### Open-submanifold restriction operators and sheaf separatedness -/

section Restrictions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Restriction of a smooth real function along an inclusion `h : V ≤ W` of open submanifolds. -/
def restrictFun {V W : Opens M} (h : V ≤ W) (f : C^∞⟮I, W; ℝ⟯) : C^∞⟮I, V; ℝ⟯ :=
  f.comp ⟨Opens.inclusion h, contMDiff_inclusion h⟩

/-- Pointwise evaluation of `restrictFun h f`. -/
@[simp, grind =]
theorem restrictFun_apply {V W : Opens M} (h : V ≤ W) (f : C^∞⟮I, W; ℝ⟯) (x : V) :
    restrictFun h f x = f (Opens.inclusion h x) := by rfl

private lemma apply_inclusion_comp {V₁ V₂ V₃ : Opens M} (f : C^∞⟮I, V₃; ℝ⟯)
    (h₁ : V₁ ≤ V₂) (h₂ : V₂ ≤ V₃) (x : V₁) :
    f (Opens.inclusion h₂ (Opens.inclusion h₁ x)) = f (Opens.inclusion (h₁.trans h₂) x) :=
  rfl

section SmoothnessOne

variable [IsManifold I 1 M]

/-- Restriction of a global smooth `k`-form on `M` to an open submanifold `V : Opens M`. -/
def restrictGlobal {k : ℕ} (V : Opens M) : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I V ℝ k :=
  SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val

/-- Definitional formula for `restrictGlobal`. -/
theorem restrictGlobal_def {k : ℕ} (V : Opens M) :
    restrictGlobal (I := I) (k := k) V =
      SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val := by rfl

/-- Restriction of a smooth `k`-form along an inclusion `h : V ≤ W` of open submanifolds. -/
def restrictOpens {k : ℕ} {V W : Opens M} (h : V ≤ W) :
    SmoothForm I W ℝ k →ₗ[ℝ] SmoothForm I V ℝ k :=
  SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h)

/-- Definitional formula for `restrictOpens`. -/
theorem restrictOpens_def {k : ℕ} {V W : Opens M} (h : V ≤ W) :
    restrictOpens (I := I) (k := k) h =
      SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) := by rfl

/-- Identity law for `restrictOpens`. -/
@[simp]
theorem restrictOpens_refl {k : ℕ} (V : Opens M) :
    restrictOpens (I := I) (k := k) (le_refl V) = LinearMap.id := by
  have hid : Opens.inclusion (le_refl V) = id := rfl
  simp only [restrictOpens_def, hid, SmoothForm.mpullback_id]

/-- Contravariant functoriality `restrictOpens (h₁.trans h₂) = restrictOpens h₁ ∘ restrictOpens h₂`
along nested open subsets `U₁ ≤ U₂ ≤ U₃`. -/
theorem restrictOpens_comp {k : ℕ} {U₁ U₂ U₃ : Opens M} (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₃)
    (φ : SmoothForm I U₃ ℝ k) :
    restrictOpens (h₁.trans h₂) φ = restrictOpens h₁ (restrictOpens h₂ φ) := by
  rw [restrictOpens_def, restrictOpens_def, restrictOpens_def, SmoothForm.mpullback_mpullback]
  rfl

/-- Compatibility of `restrictOpens` with `restrictGlobal`: restricting from `M` to `W` and then to
`V ≤ W` agrees with restricting directly from `M` to `V`. -/
theorem restrictOpens_comp_restrictGlobal {k : ℕ} {V W : Opens M} (h : V ≤ W)
    (φ : SmoothForm I M ℝ k) :
    restrictOpens h (restrictGlobal W φ) = restrictGlobal V φ := by
  rw [restrictOpens_def, restrictGlobal_def, restrictGlobal_def, SmoothForm.mpullback_mpullback]
  rfl

/-- Viewing `restrictFun h f` as a `0`-form agrees with `restrictOpens h (SmoothForm.ofFunction f)`.
-/
theorem ofFunction_restrictFun {V W : Opens M} (h : V ≤ W) (f : C^∞⟮I, W; ℝ⟯) :
    SmoothForm.ofFunction (restrictFun h f) = restrictOpens h (SmoothForm.ofFunction f) := by
  ext x v
  rw [restrictOpens_def, SmoothForm.mpullback_apply, SmoothForm.coe_ofFunction,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, RoughForm.ofFunction_apply,
    restrictFun_apply]

private lemma ofFunction_add (f g : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.ofFunction (f + g) = SmoothForm.ofFunction f + SmoothForm.ofFunction g := by
  rw [← SmoothForm.ofFunctionLinearMap_apply, map_add, SmoothForm.ofFunctionLinearMap_apply,
    SmoothForm.ofFunctionLinearMap_apply]

private lemma ofFunction_sub (f g : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.ofFunction (f - g) = SmoothForm.ofFunction f - SmoothForm.ofFunction g := by
  rw [← SmoothForm.ofFunctionLinearMap_apply, map_sub, SmoothForm.ofFunctionLinearMap_apply,
    SmoothForm.ofFunctionLinearMap_apply]

/-- Sheaf separatedness of smooth `k`-forms on an open cover: if `U` covers `M` and two global
smooth `k`-forms have equal restrictions on every patch `U α`, then they are equal on `M`. -/
theorem eq_of_forall_restrictGlobal_eq {ι : Type*} {k : ℕ} {U : ι → Opens M}
    (hcov : ∀ x : M, ∃ α : ι, x ∈ U α) {ω₁ ω₂ : SmoothForm I M ℝ k}
    (h : ∀ α : ι, restrictGlobal (U α) ω₁ = restrictGlobal (U α) ω₂) :
    ω₁ = ω₂ := by
  ext x v
  obtain ⟨α, hx⟩ := hcov x
  let u : U α := ⟨x, hx⟩
  let w : Fin k → TangentSpace I u := fun i ↦
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) u).symm (v i)
  have hu := congrArg (fun φ : SmoothForm I (U α) ℝ k ↦ φ.1 u w) (h α)
  simp only [restrictGlobal_def, SmoothForm.mpullback_apply,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, w,
    ContinuousLinearEquiv.apply_symm_apply] at hu
  exact hu

end SmoothnessOne

section SmoothnessTwo

variable [IsManifold I 2 M]

/-- Exterior differentiation commutes with `restrictGlobal`. -/
theorem mextDerivₗ_restrictGlobal {k : ℕ} (V : Opens M) (φ : SmoothForm I M ℝ k) :
    mextDerivₗ I k (restrictGlobal V φ) = restrictGlobal V (mextDerivₗ I k φ) := by
  rw [restrictGlobal_def, restrictGlobal_def, SmoothForm.mextDerivₗ_mpullback]

/-- Exterior differentiation commutes with `restrictOpens`. -/
theorem mextDerivₗ_restrictOpens {k : ℕ} {V W : Opens M} (h : V ≤ W) (φ : SmoothForm I W ℝ k) :
    mextDerivₗ I k (restrictOpens h φ) = restrictOpens h (mextDerivₗ I k φ) := by
  rw [restrictOpens_def, restrictOpens_def, SmoothForm.mextDerivₗ_mpullback]

/-- Exterior differentiation of `restrictFun h f` commutes with `restrictOpens h`. -/
theorem mextDerivₗ_ofFunction_restrictFun {V W : Opens M} (h : V ≤ W) (f : C^∞⟮I, W; ℝ⟯) :
    mextDerivₗ I 0 (SmoothForm.ofFunction (restrictFun h f)) =
      restrictOpens h (mextDerivₗ I 0 (SmoothForm.ofFunction f)) := by
  rw [ofFunction_restrictFun, mextDerivₗ_restrictOpens]

end SmoothnessTwo

end Restrictions

/-! ### Degree-`2` Čech–Deligne differential cocycles and curvature `3`-forms -/

section Cocycles

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- A degree-`2` Čech–Deligne differential cocycle `(B_α, Λ_{αβ}, G_{αβγ})` on an open family
`U : ι → Opens M` of a smooth manifold `M` with period subgroup `Γ : AddSubgroup ℝ` (e.g. `2πℤ` for
abelian bundle gerbes with connection). -/
@[ext]
structure DeligneTwoCocycle (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (U : ι → Opens M) (Γ : AddSubgroup ℝ) where
  /-- Local `2`-form potentials `B_α ∈ Ω²(U_α)` (Kalb–Ramond curving). -/
  B : (α : ι) → SmoothForm I (U α) ℝ 2
  /-- Double-overlap `1`-form gauge transformations `Λ_{αβ} ∈ Ω¹(U_α ∩ U_β)`. -/
  Λ : (α β : ι) → SmoothForm I (U α ⊓ U β : Opens M) ℝ 1
  /-- Triple-overlap scalar transition potentials `G_{αβγ} ∈ C^∞(U_α ∩ U_β ∩ U_γ, ℝ)`. -/
  G : (α β γ : ι) → C^∞⟮I, (U α ⊓ U β ⊓ U γ : Opens M); ℝ⟯
  /-- Patching law `B_β|_{U_α ∩ U_β} - B_α|_{U_α ∩ U_β} = d Λ_{αβ}` on double overlaps. -/
  overlap_two (α β : ι) :
    restrictOpens inf_le_right (B β) - restrictOpens inf_le_left (B α) =
      mextDerivₗ I 1 (Λ α β)
  /-- Patching law `Λ_{βγ} - Λ_{αγ} + Λ_{αβ} = d G_{αβγ}` on triple overlaps. -/
  overlap_three (α β γ : ι) :
    restrictOpens (le_overlap₂₃ (U α) (U β) (U γ)) (Λ β γ) -
      restrictOpens (le_overlap₁₃ (U α) (U β) (U γ)) (Λ α γ) +
      restrictOpens (le_overlap₁₂ (U α) (U β) (U γ)) (Λ α β) =
      mextDerivₗ I 0 (SmoothForm.ofFunction (G α β γ))
  /-- Integrality / period cocycle law `G_{βγδ} - G_{αγδ} + G_{αβδ} - G_{αβγ} ∈ Γ` on four-fold
  overlaps. -/
  overlap_four (α β γ δ : ι) (x : (U α ⊓ U β ⊓ U γ ⊓ U δ : Opens M)) :
    G β γ δ (Opens.inclusion (le_triple₂₃₄ (U α) (U β) (U γ) (U δ)) x) -
      G α γ δ (Opens.inclusion (le_triple₁₃₄ (U α) (U β) (U γ) (U δ)) x) +
      G α β δ (Opens.inclusion (le_triple₁₂₄ (U α) (U β) (U γ) (U δ)) x) -
      G α β γ (Opens.inclusion (le_triple₁₂₃ (U α) (U β) (U γ) (U δ)) x) ∈ Γ

namespace DeligneTwoCocycle

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {U : ι → Opens M} {Γ : AddSubgroup ℝ}

/-- Monotonicity of `DeligneTwoCocycle` in the period subgroup `Γ₁ ≤ Γ₂`. -/
def mono {Γ₁ Γ₂ : AddSubgroup ℝ} (hΓ : Γ₁ ≤ Γ₂) (C : DeligneTwoCocycle I U Γ₁) :
    DeligneTwoCocycle I U Γ₂ where
  B := C.B
  Λ := C.Λ
  G := C.G
  overlap_two := C.overlap_two
  overlap_three := C.overlap_three
  overlap_four α β γ δ x := hΓ (C.overlap_four α β γ δ x)

/-- Zero Čech–Deligne `2`-cocycle. -/
instance instZero : Zero (DeligneTwoCocycle I U Γ) where
  zero :=
    { B := fun _ ↦ 0
      Λ := fun _ _ ↦ 0
      G := fun _ _ _ ↦ 0
      overlap_two := fun _ _ ↦ by simp
      overlap_three := fun _ _ _ ↦ by simp [← SmoothForm.ofFunctionLinearMap_apply]
      overlap_four := fun _ _ _ _ _ ↦ by simp }

/-- Sum of two Čech–Deligne `2`-cocycles. -/
instance instAdd : Add (DeligneTwoCocycle I U Γ) where
  add C₁ C₂ :=
    { B := fun α ↦ C₁.B α + C₂.B α
      Λ := fun α β ↦ C₁.Λ α β + C₂.Λ α β
      G := fun α β γ ↦ C₁.G α β γ + C₂.G α β γ
      overlap_two := fun α β ↦ by
        rw [map_add, map_add, map_add, ← C₁.overlap_two α β, ← C₂.overlap_two α β]
        abel
      overlap_three := fun α β γ ↦ by
        rw [map_add, map_add, map_add, ← SmoothForm.ofFunctionLinearMap_apply, map_add,
          SmoothForm.ofFunctionLinearMap_apply, SmoothForm.ofFunctionLinearMap_apply, map_add,
          ← C₁.overlap_three α β γ, ← C₂.overlap_three α β γ]
        abel
      overlap_four := fun α β γ δ x ↦ by
        have hsum :
            (C₁.G β γ δ + C₂.G β γ δ)
                (Opens.inclusion (le_triple₂₃₄ (U α) (U β) (U γ) (U δ)) x) -
              (C₁.G α γ δ + C₂.G α γ δ)
                (Opens.inclusion (le_triple₁₃₄ (U α) (U β) (U γ) (U δ)) x) +
              (C₁.G α β δ + C₂.G α β δ)
                (Opens.inclusion (le_triple₁₂₄ (U α) (U β) (U γ) (U δ)) x) -
              (C₁.G α β γ + C₂.G α β γ)
                (Opens.inclusion (le_triple₁₂₃ (U α) (U β) (U γ) (U δ)) x) =
              (C₁.G β γ δ (Opens.inclusion (le_triple₂₃₄ (U α) (U β) (U γ) (U δ)) x) -
                C₁.G α γ δ (Opens.inclusion (le_triple₁₃₄ (U α) (U β) (U γ) (U δ)) x) +
                C₁.G α β δ (Opens.inclusion (le_triple₁₂₄ (U α) (U β) (U γ) (U δ)) x) -
                C₁.G α β γ (Opens.inclusion (le_triple₁₂₃ (U α) (U β) (U γ) (U δ)) x)) +
              (C₂.G β γ δ (Opens.inclusion (le_triple₂₃₄ (U α) (U β) (U γ) (U δ)) x) -
                C₂.G α γ δ (Opens.inclusion (le_triple₁₃₄ (U α) (U β) (U γ) (U δ)) x) +
                C₂.G α β δ (Opens.inclusion (le_triple₁₂₄ (U α) (U β) (U γ) (U δ)) x) -
                C₂.G α β γ (Opens.inclusion (le_triple₁₂₃ (U α) (U β) (U γ) (U δ)) x)) := by
          simp only [ContMDiffMap.coe_add, Pi.add_apply]; abel
        rw [hsum]
        exact Γ.add_mem (C₁.overlap_four α β γ δ x) (C₂.overlap_four α β γ δ x) }

/-- Negation of a Čech–Deligne `2`-cocycle. -/
instance instNeg : Neg (DeligneTwoCocycle I U Γ) where
  neg C :=
    { B := fun α ↦ -C.B α
      Λ := fun α β ↦ -C.Λ α β
      G := fun α β γ ↦ -C.G α β γ
      overlap_two := fun α β ↦ by
        rw [map_neg, map_neg, map_neg, ← C.overlap_two α β]; abel
      overlap_three := fun α β γ ↦ by
        rw [map_neg, map_neg, map_neg, ← SmoothForm.ofFunctionLinearMap_apply, map_neg,
          SmoothForm.ofFunctionLinearMap_apply, map_neg, ← C.overlap_three α β γ]; abel
      overlap_four := fun α β γ δ x ↦ by
        have hneg :
            (-C.G β γ δ) (Opens.inclusion (le_triple₂₃₄ (U α) (U β) (U γ) (U δ)) x) -
              (-C.G α γ δ) (Opens.inclusion (le_triple₁₃₄ (U α) (U β) (U γ) (U δ)) x) +
              (-C.G α β δ) (Opens.inclusion (le_triple₁₂₄ (U α) (U β) (U γ) (U δ)) x) -
              (-C.G α β γ) (Opens.inclusion (le_triple₁₂₃ (U α) (U β) (U γ) (U δ)) x) =
              -(C.G β γ δ (Opens.inclusion (le_triple₂₃₄ (U α) (U β) (U γ) (U δ)) x) -
                C.G α γ δ (Opens.inclusion (le_triple₁₃₄ (U α) (U β) (U γ) (U δ)) x) +
                C.G α β δ (Opens.inclusion (le_triple₁₂₄ (U α) (U β) (U γ) (U δ)) x) -
                C.G α β γ (Opens.inclusion (le_triple₁₂₃ (U α) (U β) (U γ) (U δ)) x)) := by
          simp only [ContMDiffMap.coe_neg, Pi.neg_apply]; abel
        rw [hneg]
        exact Γ.neg_mem (C.overlap_four α β γ δ x) }

@[simp] theorem zero_B (α : ι) : (0 : DeligneTwoCocycle I U Γ).B α = 0 := by rfl

@[simp] theorem zero_Λ (α β : ι) : (0 : DeligneTwoCocycle I U Γ).Λ α β = 0 := by rfl

@[simp] theorem zero_G (α β γ : ι) : (0 : DeligneTwoCocycle I U Γ).G α β γ = 0 := by rfl

@[simp] theorem add_B (C₁ C₂ : DeligneTwoCocycle I U Γ) (α : ι) :
    (C₁ + C₂).B α = C₁.B α + C₂.B α := by rfl

@[simp] theorem add_Λ (C₁ C₂ : DeligneTwoCocycle I U Γ) (α β : ι) :
    (C₁ + C₂).Λ α β = C₁.Λ α β + C₂.Λ α β := by rfl

@[simp] theorem add_G (C₁ C₂ : DeligneTwoCocycle I U Γ) (α β γ : ι) :
    (C₁ + C₂).G α β γ = C₁.G α β γ + C₂.G α β γ := by rfl

@[simp] theorem neg_B (C : DeligneTwoCocycle I U Γ) (α : ι) : (-C).B α = -C.B α := by rfl

@[simp] theorem neg_Λ (C : DeligneTwoCocycle I U Γ) (α β : ι) : (-C).Λ α β = -C.Λ α β := by rfl

@[simp] theorem neg_G (C : DeligneTwoCocycle I U Γ) (α β γ : ι) :
    (-C).G α β γ = -C.G α β γ := by rfl

/-- Degree-`2` Čech–Deligne cocycles on `U` with periods in `Γ` form an abelian group. -/
instance instAddCommGroup : AddCommGroup (DeligneTwoCocycle I U Γ) where
  add_assoc C₁ C₂ C₃ := by ext <;> simp [add_assoc]
  zero_add C := by ext <;> simp
  add_zero C := by ext <;> simp
  neg_add_cancel C := by ext <;> simp
  add_comm C₁ C₂ := by ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- **Double-overlap closure of local `3`-form curvatures**: for every Čech–Deligne `2`-cocycle
`C`, `(d B_β)|_{U_α ∩ U_β} = (d B_α)|_{U_α ∩ U_β}`. -/
theorem mextDerivₗ_B_overlap_eq (C : DeligneTwoCocycle I U Γ) (α β : ι) :
    restrictOpens inf_le_right (mextDerivₗ I 2 (C.B β)) =
      restrictOpens inf_le_left (mextDerivₗ I 2 (C.B α)) := by
  have hd := congrArg (mextDerivₗ I 2) (C.overlap_two α β)
  have hd2 : mextDerivₗ I 2 (mextDerivₗ I 1 (C.Λ α β)) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) (C.Λ α β)
  rw [map_sub, mextDerivₗ_restrictOpens, mextDerivₗ_restrictOpens, hd2] at hd
  exact sub_eq_zero.mp hd

/-- Cyclic Čech reformulation `Λ_{αβ} + Λ_{βγ} + Λ_{γα} = d G_{αβγ}` on `U_α ∩ U_β ∩ U_γ` whenever
`Λ_{γα}|_{U_{αβγ}} = -Λ_{αγ}|_{U_{αβγ}}`. -/
theorem overlap_three_cyclic (C : DeligneTwoCocycle I U Γ) {α β γ : ι}
    {hγα : U α ⊓ U β ⊓ U γ ≤ U γ ⊓ U α}
    (hskew : restrictOpens hγα (C.Λ γ α) =
      -restrictOpens (le_overlap₁₃ (U α) (U β) (U γ)) (C.Λ α γ)) :
    restrictOpens (le_overlap₁₂ (U α) (U β) (U γ)) (C.Λ α β) +
      restrictOpens (le_overlap₂₃ (U α) (U β) (U γ)) (C.Λ β γ) +
      restrictOpens hγα (C.Λ γ α) =
      mextDerivₗ I 0 (SmoothForm.ofFunction (C.G α β γ)) := by
  rw [hskew, ← C.overlap_three α β γ]
  abel

/-- A global smooth `3`-form `H_curv ∈ Ω³(M)` is the curvature of `C` if `H_curv|_{U_α} = d B_α`
on every patch `U_α`. -/
def IsCurvatureOf (C : DeligneTwoCocycle I U Γ) (H_curv : SmoothForm I M ℝ 3) : Prop :=
  ∀ α : ι, restrictGlobal (U α) H_curv = mextDerivₗ I 2 (C.B α)

@[simp, grind =]
theorem isCurvatureOf_iff (C : DeligneTwoCocycle I U Γ) (H_curv : SmoothForm I M ℝ 3) :
    C.IsCurvatureOf H_curv ↔ ∀ α : ι, restrictGlobal (U α) H_curv = mextDerivₗ I 2 (C.B α) :=
  Iff.rfl

/-- Uniqueness of the global curvature `3`-form of a Čech–Deligne `2`-cocycle on an open cover. -/
theorem IsCurvatureOf.unique {C : DeligneTwoCocycle I U Γ}
    (hcov : ∀ x : M, ∃ α : ι, x ∈ U α) {H₁ H₂ : SmoothForm I M ℝ 3}
    (h₁ : C.IsCurvatureOf H₁) (h₂ : C.IsCurvatureOf H₂) :
    H₁ = H₂ :=
  eq_of_forall_restrictGlobal_eq hcov fun α ↦ (h₁ α).trans (h₂ α).symm

/-- **Global Bianchi identity (`dH = 0`)**: on an open cover of `M`, every global curvature
`3`-form `H_curv` of a Čech–Deligne `2`-cocycle `C` is closed. -/
theorem IsCurvatureOf.isClosed {C : DeligneTwoCocycle I U Γ}
    (hcov : ∀ x : M, ∃ α : ι, x ∈ U α) {H_curv : SmoothForm I M ℝ 3}
    (hH : C.IsCurvatureOf H_curv) :
    H_curv.IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  refine eq_of_forall_restrictGlobal_eq hcov fun α ↦ ?_
  rw [← mextDerivₗ_restrictGlobal, hH α, map_zero]
  exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 2) (C.B α)

/-- A Čech–Deligne `2`-cocycle is *flat* if `d B_α = 0` on every open patch `U_α`. -/
def IsFlat (C : DeligneTwoCocycle I U Γ) : Prop :=
  ∀ α : ι, (C.B α).IsClosed

@[simp, grind =]
theorem isFlat_iff (C : DeligneTwoCocycle I U Γ) :
    C.IsFlat ↔ ∀ α : ι, (C.B α).IsClosed := Iff.rfl

/-- `0` is a global curvature `3`-form of `C` if and only if `C` is flat. -/
theorem isCurvatureOf_zero_iff_isFlat (C : DeligneTwoCocycle I U Γ) :
    C.IsCurvatureOf 0 ↔ C.IsFlat := by
  simp only [isCurvatureOf_iff, isFlat_iff, map_zero, SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  exact ⟨fun h α ↦ (h α).symm, fun h α ↦ (h α).symm⟩

end DeligneTwoCocycle

/-! ### `1`-morphism gauge coboundaries and `2`-morphism gauge-of-gauge transformations -/

/-- Local `(η_α, η_{αβ})` gauge transformation (`1`-coboundary) data on an open family
`U : ι → Opens M`. -/
@[ext]
structure DeligneOneCoboundary (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (U : ι → Opens M) where
  /-- Patchwise `1`-form gauge parameters `η_α ∈ Ω¹(U_α)`. -/
  η : (α : ι) → SmoothForm I (U α) ℝ 1
  /-- Double-overlap scalar gauge parameters `η_{αβ} ∈ C^∞(U_α ∩ U_β, ℝ)`. -/
  η₂ : (α β : ι) → C^∞⟮I, (U α ⊓ U β : Opens M); ℝ⟯

namespace DeligneOneCoboundary

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {U : ι → Opens M}

instance instZero : Zero (DeligneOneCoboundary I U) where
  zero := ⟨fun _ ↦ 0, fun _ _ ↦ 0⟩

instance instAdd : Add (DeligneOneCoboundary I U) where
  add E₁ E₂ := ⟨fun α ↦ E₁.η α + E₂.η α, fun α β ↦ E₁.η₂ α β + E₂.η₂ α β⟩

instance instNeg : Neg (DeligneOneCoboundary I U) where
  neg E := ⟨fun α ↦ -E.η α, fun α β ↦ -E.η₂ α β⟩

@[simp] theorem zero_η (α : ι) : (0 : DeligneOneCoboundary I U).η α = 0 := by rfl

@[simp] theorem zero_η₂ (α β : ι) : (0 : DeligneOneCoboundary I U).η₂ α β = 0 := by rfl

@[simp] theorem add_η (E₁ E₂ : DeligneOneCoboundary I U) (α : ι) :
    (E₁ + E₂).η α = E₁.η α + E₂.η α := by rfl

@[simp] theorem add_η₂ (E₁ E₂ : DeligneOneCoboundary I U) (α β : ι) :
    (E₁ + E₂).η₂ α β = E₁.η₂ α β + E₂.η₂ α β := by rfl

@[simp] theorem neg_η (E : DeligneOneCoboundary I U) (α : ι) : (-E).η α = -E.η α := by rfl

@[simp] theorem neg_η₂ (E : DeligneOneCoboundary I U) (α β : ι) :
    (-E).η₂ α β = -E.η₂ α β := by rfl

/-- `DeligneOneCoboundary I U` forms an abelian group under pointwise addition. -/
instance instAddCommGroup : AddCommGroup (DeligneOneCoboundary I U) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Pure Čech–Deligne coboundary `2`-cocycle `(dη_α, η_β - η_α + dη_{αβ}, η_{βγ} - η_{αγ} + η_{αβ})`
generated by `(η_α, η_{αβ})`, valid for every period subgroup `Γ`. -/
def coboundaryCocycle (Γ : AddSubgroup ℝ) (E : DeligneOneCoboundary I U) :
    DeligneTwoCocycle I U Γ where
  B α := mextDerivₗ I 1 (E.η α)
  Λ α β := restrictOpens inf_le_right (E.η β) - restrictOpens inf_le_left (E.η α) +
    mextDerivₗ I 0 (SmoothForm.ofFunction (E.η₂ α β))
  G α β γ := restrictFun (le_overlap₂₃ (U α) (U β) (U γ)) (E.η₂ β γ) -
    restrictFun (le_overlap₁₃ (U α) (U β) (U γ)) (E.η₂ α γ) +
    restrictFun (le_overlap₁₂ (U α) (U β) (U γ)) (E.η₂ α β)
  overlap_two α β := by
    have hd2 : mextDerivₗ I 1 (mextDerivₗ I 0 (SmoothForm.ofFunction (E.η₂ α β))) = 0 :=
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) (SmoothForm.ofFunction (E.η₂ α β))
    rw [map_add, map_sub, hd2, add_zero, mextDerivₗ_restrictOpens, mextDerivₗ_restrictOpens]
  overlap_three α β γ := by
    simp only [ofFunction_add, ofFunction_sub, map_add, map_sub,
      mextDerivₗ_ofFunction_restrictFun, ← restrictOpens_comp]
    abel
  overlap_four α β γ δ x := by
    have hzero :
        (restrictFun (le_overlap₂₃ (U β) (U γ) (U δ)) (E.η₂ γ δ) -
            restrictFun (le_overlap₁₃ (U β) (U γ) (U δ)) (E.η₂ β δ) +
            restrictFun (le_overlap₁₂ (U β) (U γ) (U δ)) (E.η₂ β γ))
            (Opens.inclusion (le_triple₂₃₄ (U α) (U β) (U γ) (U δ)) x) -
          (restrictFun (le_overlap₂₃ (U α) (U γ) (U δ)) (E.η₂ γ δ) -
            restrictFun (le_overlap₁₃ (U α) (U γ) (U δ)) (E.η₂ α δ) +
            restrictFun (le_overlap₁₂ (U α) (U γ) (U δ)) (E.η₂ α γ))
            (Opens.inclusion (le_triple₁₃₄ (U α) (U β) (U γ) (U δ)) x) +
          (restrictFun (le_overlap₂₃ (U α) (U β) (U δ)) (E.η₂ β δ) -
            restrictFun (le_overlap₁₃ (U α) (U β) (U δ)) (E.η₂ α δ) +
            restrictFun (le_overlap₁₂ (U α) (U β) (U δ)) (E.η₂ α β))
            (Opens.inclusion (le_triple₁₂₄ (U α) (U β) (U γ) (U δ)) x) -
          (restrictFun (le_overlap₂₃ (U α) (U β) (U γ)) (E.η₂ β γ) -
            restrictFun (le_overlap₁₃ (U α) (U β) (U γ)) (E.η₂ α γ) +
            restrictFun (le_overlap₁₂ (U α) (U β) (U γ)) (E.η₂ α β))
            (Opens.inclusion (le_triple₁₂₃ (U α) (U β) (U γ) (U δ)) x) = 0 := by
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.add_apply, Pi.sub_apply,
        restrictFun_apply, apply_inclusion_comp]
      abel
    rw [hzero]
    exact Γ.zero_mem

/-- Every pure coboundary `2`-cocycle is flat (`d(dη_α) = 0`). -/
theorem isFlat_coboundaryCocycle (Γ : AddSubgroup ℝ) (E : DeligneOneCoboundary I U) :
    (E.coboundaryCocycle Γ).IsFlat := fun α ↦ SmoothForm.isClosed_mextDerivₗ (E.η α)

/-- Additivity `(E₁ + E₂).coboundaryCocycle Γ = E₁.coboundaryCocycle Γ + E₂.coboundaryCocycle Γ`. -/
theorem coboundaryCocycle_add (Γ : AddSubgroup ℝ) (E₁ E₂ : DeligneOneCoboundary I U) :
    (E₁ + E₂).coboundaryCocycle Γ = E₁.coboundaryCocycle Γ + E₂.coboundaryCocycle Γ := by
  refine DeligneTwoCocycle.ext ?_ ?_ ?_
  · funext α
    simp [coboundaryCocycle, map_add]
  · funext α β
    simp only [coboundaryCocycle, DeligneTwoCocycle.add_Λ, add_η, add_η₂,
      ← SmoothForm.ofFunctionLinearMap_apply, map_add]
    abel
  · funext α β γ
    ext x
    simp only [coboundaryCocycle, DeligneTwoCocycle.add_G, add_η₂, ContMDiffMap.coe_add,
      ContMDiffMap.coe_sub, Pi.add_apply, Pi.sub_apply, restrictFun_apply]
    abel

/-- `2`-morphism (gauge-of-gauge) transformation `ε ↦ (dε_α, ε_α|_{αβ} - ε_β|_{αβ})` induced by
local smooth functions `ε_α ∈ C^∞(U_α, ℝ)`. -/
def gaugeOfGauge (ε : (α : ι) → C^∞⟮I, U α; ℝ⟯) : DeligneOneCoboundary I U where
  η α := mextDerivₗ I 0 (SmoothForm.ofFunction (ε α))
  η₂ α β := restrictFun inf_le_left (ε α) - restrictFun inf_le_right (ε β)

/-- **Triviality of `2`-gauge coboundaries on `2`-cocycles**: a gauge-of-gauge parameter `ε`
induces the identically zero `2`-cocycle shift `(gaugeOfGauge ε).coboundaryCocycle Γ = 0`. -/
@[simp]
theorem coboundaryCocycle_gaugeOfGauge (Γ : AddSubgroup ℝ) (ε : (α : ι) → C^∞⟮I, U α; ℝ⟯) :
    (gaugeOfGauge ε).coboundaryCocycle Γ = 0 := by
  refine DeligneTwoCocycle.ext ?_ ?_ ?_
  · funext α
    exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) (SmoothForm.ofFunction (ε α))
  · funext α β
    simp only [coboundaryCocycle, gaugeOfGauge, DeligneTwoCocycle.zero_Λ, ofFunction_sub,
      map_sub, mextDerivₗ_ofFunction_restrictFun]
    abel
  · funext α β γ
    ext x
    simp only [coboundaryCocycle, gaugeOfGauge, DeligneTwoCocycle.zero_G, ContMDiffMap.coe_zero,
      ContMDiffMap.coe_add, ContMDiffMap.coe_sub, Pi.zero_apply, Pi.add_apply, Pi.sub_apply,
      restrictFun_apply, apply_inclusion_comp]
    abel

end DeligneOneCoboundary

namespace DeligneTwoCocycle

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {U : ι → Opens M} {Γ : AddSubgroup ℝ}

/-- Gauge action of a `1`-coboundary `E = (η_α, η_{αβ})` on a Čech–Deligne `2`-cocycle `C`:
`B_α ↦ B_α + dη_α`, `Λ_{αβ} ↦ Λ_{αβ} + η_β - η_α + dη_{αβ}`,
`G_{αβγ} ↦ G_{αβγ} + η_{βγ} - η_{αγ} + η_{αβ}`. -/
def gaugeTransform (C : DeligneTwoCocycle I U Γ) (E : DeligneOneCoboundary I U) :
    DeligneTwoCocycle I U Γ :=
  C + E.coboundaryCocycle Γ

theorem gaugeTransform_def (C : DeligneTwoCocycle I U Γ) (E : DeligneOneCoboundary I U) :
    C.gaugeTransform E = C + E.coboundaryCocycle Γ := by rfl

/-- **Gauge invariance of global curvature**: shifting a Čech–Deligne `2`-cocycle `C` by any
`1`-coboundary `E` preserves its global curvature `3`-form `H_curv`. -/
theorem isCurvatureOf_gaugeTransform_iff (C : DeligneTwoCocycle I U Γ)
    (E : DeligneOneCoboundary I U) (H_curv : SmoothForm I M ℝ 3) :
    (C.gaugeTransform E).IsCurvatureOf H_curv ↔ C.IsCurvatureOf H_curv := by
  simp only [isCurvatureOf_iff, gaugeTransform_def, add_B, DeligneOneCoboundary.coboundaryCocycle,
    map_add]
  refine forall_congr' fun α ↦ ?_
  have hd2 : mextDerivₗ I 2 (mextDerivₗ I 1 (E.η α)) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) (E.η α)
  rw [hd2, add_zero]

/-- Shifting a `1`-coboundary `E` by a `2`-morphism `gaugeOfGauge ε` leaves the gauge-transformed
`2`-cocycle strictly unchanged. -/
@[simp]
theorem gaugeTransform_add_gaugeOfGauge (C : DeligneTwoCocycle I U Γ)
    (E : DeligneOneCoboundary I U) (ε : (α : ι) → C^∞⟮I, U α; ℝ⟯) :
    C.gaugeTransform (E + DeligneOneCoboundary.gaugeOfGauge ε) = C.gaugeTransform E := by
  rw [gaugeTransform_def, gaugeTransform_def, DeligneOneCoboundary.coboundaryCocycle_add,
    DeligneOneCoboundary.coboundaryCocycle_gaugeOfGauge, add_zero]

end DeligneTwoCocycle

end Cocycles

end DeligneCohomology
