module

public import PaperLib.AlgebraicGeometry.Divisor.Numerical
public import Mathlib.Analysis.Convex.Cone.Closure
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

import PaperLib.AlgebraicGeometry.CartierDivisor.LinearSystem
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

/-!
# Cone Interiors, Positivity Cones in Néron–Severi Spaces, and Kleiman's Criterion

This module develops the convex-geometric and algebro-geometric foundations of positivity cones in
real numerical quotients (Néron–Severi spaces) and on Picard groups of schemes:
1. **Interior convex cones and closure-interior absorption**: topological interiors of convex and
   pointed cones (`ConvexCone.interior`, `PointedCone.interior`), absorption of closure elements
   into the interior (`ConvexCone.add_mem_interior_of_mem_closure`), and open linear perturbations
   in topological `ℝ`-vector spaces (`PointedCone.exists_abs_lt_add_smul_mem_interior`,
   `PointedCone.exists_nat_pos_smul_sub_mem_interior`).
2. **Positivity cones on numerical quotients**: effective, pseudoeffective, big, and ample cones
   (`TauCeti.effectiveCone`, `TauCeti.pseudoeffectiveCone`, `TauCeti.bigCone`,
   `TauCeti.ampleCone`) in `ℝ ⊗[ℤ] LeftNumericalQuotient b`, together with nef-cone inclusions and
   big-plus-pseudoeffective absorption.
3. **Line-bundle classes with nonzero global sections**: `LineBundleClass.HasNonzeroSection`,
   generic-point nonvanishing of nonzero global sections on integral schemes
   (`AlgebraicGeometry.Scheme.Modules.genericPoint_mem_nonvanishingLocus_of_ne_zero`), and
   multiplicative closure on `LineBundleClass X`.
4. **Kleiman's positivity criterion**: characterization of the interior of a dual cone with a
   compact radial cross-section (`PointedCone.mem_interior_dual_flip_iff`) and its specializations
   to `TauCeti.nefCone`, plus `[Nontrivial]` witnesses on `Fin 2 → ℝ` and `projectiveLine K`.

## Main declarations

- `ConvexCone.interior`, `PointedCone.interior`, `ConvexCone.add_mem_interior_of_mem_closure`,
  `PointedCone.add_mem_interior_of_mem_closure`,
  `PointedCone.exists_abs_lt_add_smul_mem_interior`,
  `PointedCone.exists_nat_pos_smul_sub_mem_interior`: interior convex cones, closure-interior
  absorption, and Archimedean interior absorption.
- `TauCeti.effectiveCone`, `TauCeti.pseudoeffectiveCone`, `TauCeti.bigCone`, `TauCeti.ampleCone`,
  `TauCeti.ampleCone_subset_nefCone`, `TauCeti.isClosed_nefCone`,
  `TauCeti.closure_ampleCone_subset_nefCone`,
  `TauCeti.add_mem_bigCone_of_mem_pseudoeffectiveCone`: positivity cones in real numerical
  quotients and their inclusion and absorption laws.
- `TauCeti.AlgebraicGeometry.LineBundleClass.HasNonzeroSection`,
  `AlgebraicGeometry.Scheme.Modules.genericPoint_mem_nonvanishingLocus_of_ne_zero`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.hasNonzeroSection_one`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.HasNonzeroSection.mul`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.HasNonzeroSection.pow`: nonzero global sections of
  Picard classes and generic-point nonvanishing on integral schemes.
- `PointedCone.mem_interior_dual_flip_iff`, `TauCeti.mem_interior_nefCone_iff_of_eq_dual`,
  `TauCeti.mem_interior_nefCone_iff`: Kleiman's interior positivity criterion for dual cones with a
  compact radial cross-section.
- `PointedCone.finTwoDotPairing`, `PointedCone.finTwoSimplexSlice`,
  `TauCeti.AlgebraicGeometry.hasNonzeroSection_twistingSheaf_one_projectiveLine`,
  `TauCeti.AlgebraicGeometry.not_hasNonzeroSection_twistingSheaf_neg_one_projectiveLine`:
  domain-authentic `[Nontrivial]` witnesses on `Fin 2 → ℝ` and `projectiveLine K`.
-/

@[expose] public section

open scoped TensorProduct

/-! ### Part 1: Interior Convex Cones and Closure-Interior Absorption -/

namespace ConvexCone

section AddAbsorption

variable {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
variable {E : Type*} [AddCommGroup E] [SMul 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- Translating an interior point of a convex cone `K` on the right by an element of `K` stays in
the topological interior of `K`. -/
theorem add_mem_interior_left (K : ConvexCone 𝕜 E) {x y : E}
    (hx : x ∈ _root_.interior (K : Set E)) (hy : y ∈ K) :
    x + y ∈ _root_.interior (K : Set E) := by
  refine mem_interior.mpr ⟨(Homeomorph.addRight y) '' _root_.interior (K : Set E), ?_,
    (Homeomorph.addRight y).isOpenMap _ isOpen_interior, ⟨x, hx, rfl⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact K.add_mem (interior_subset hz) hy

/-- Translating an element of a convex cone `K` on the right by an interior point of `K` lands in
the topological interior of `K`. -/
theorem add_mem_interior_right (K : ConvexCone 𝕜 E) {x y : E}
    (hx : x ∈ K) (hy : y ∈ _root_.interior (K : Set E)) :
    x + y ∈ _root_.interior (K : Set E) :=
  add_comm y x ▸ K.add_mem_interior_left hy hx

/-- **Closure-interior absorption for convex cones**: for every `x ∈ interior K` and
`y ∈ closure K`, the sum `x + y` lies in `interior K`. -/
theorem add_mem_interior_of_mem_closure (K : ConvexCone 𝕜 E) {x y : E}
    (hx : x ∈ _root_.interior (K : Set E)) (hy : y ∈ _root_.closure (K : Set E)) :
    x + y ∈ _root_.interior (K : Set E) := by
  let U : Set E := (fun w : E ↦ x + w) ⁻¹' _root_.interior (K : Set E)
  have hU_open : IsOpen U := isOpen_interior.preimage (continuous_const_add x)
  have h0U : (0 : E) ∈ U := by simpa [U] using hx
  obtain ⟨V₁, V₂, hV₁, hV₂, h0V₁, h0V₂, hprod⟩ :=
    isOpen_prod_iff.mp (hU_open.preimage continuous_add) 0 0 (by simpa using h0U)
  let N : Set E := (fun z : E ↦ y - z) ⁻¹' V₁
  have hN_open : IsOpen N := hV₁.preimage (continuous_const.sub continuous_id)
  have hyN : y ∈ N := by simpa [N] using h0V₁
  obtain ⟨k, hkN, hkK⟩ := mem_closure_iff.mp hy N hN_open hyN
  refine mem_interior.mpr ⟨(fun z : E ↦ z - (x + y)) ⁻¹' V₂, ?_,
    hV₂.preimage (continuous_id.sub continuous_const), by simpa using h0V₂⟩
  intro z hzV₂
  have hkV₁ : y - k ∈ V₁ := Set.mem_preimage.mp hkN
  have hzV₂' : z - (x + y) ∈ V₂ := Set.mem_preimage.mp hzV₂
  have hsum : x + ((y - k) + (z - (x + y))) ∈ _root_.interior (K : Set E) :=
    Set.mem_preimage.mp (Set.mem_preimage.mp (hprod (Set.mk_mem_prod hkV₁ hzV₂')))
  have hmem : (x + ((y - k) + (z - (x + y)))) + k ∈ K :=
    K.add_mem (interior_subset hsum) hkK
  have heq : (x + ((y - k) + (z - (x + y)))) + k = z := by abel
  exact heq ▸ hmem

end AddAbsorption

section SMulInterior

variable {𝕜 : Type*} [DivisionRing 𝕜] [PartialOrder 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousConstSMul 𝕜 E]

/-- Scaling an interior point of a convex cone `K` by a strictly positive scalar `c > 0` in an
ordered division ring stays in `interior K`. -/
theorem smul_mem_interior (K : ConvexCone 𝕜 E) {c : 𝕜} (hc : 0 < c) {x : E}
    (hx : x ∈ _root_.interior (K : Set E)) :
    c • x ∈ _root_.interior (K : Set E) := by
  refine mem_interior.mpr ⟨(Homeomorph.smulOfNeZero c hc.ne') '' _root_.interior (K : Set E), ?_,
    (Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior, ⟨x, hx, rfl⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact K.smul_mem hc (interior_subset hz)

end SMulInterior

section BundledInterior

variable {𝕜 : Type*} [DivisionRing 𝕜] [PartialOrder 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

/-- The topological interior of a convex cone `K` as a bundled `ConvexCone 𝕜 E`. -/
protected def interior (K : ConvexCone 𝕜 E) : ConvexCone 𝕜 E where
  carrier := _root_.interior (K : Set E)
  smul_mem' _ hc _ hx := K.smul_mem_interior hc hx
  add_mem' _ hx _ hy := K.add_mem_interior_left hx (interior_subset hy)

/-- Definitional unfolding of `ConvexCone.interior`. -/
theorem interior_def (K : ConvexCone 𝕜 E) :
    K.interior =
      { carrier := _root_.interior (K : Set E)
        smul_mem' := fun _ hc _ hx ↦ K.smul_mem_interior hc hx
        add_mem' := fun _ hx _ hy ↦ K.add_mem_interior_left hx (interior_subset hy) } := rfl

/-- The underlying carrier set of `K.interior` is the topological interior of `(K : Set E)`. -/
@[simp, norm_cast]
theorem coe_interior (K : ConvexCone 𝕜 E) :
    (K.interior : Set E) = _root_.interior (K : Set E) := rfl

/-- Membership in `K.interior` is equivalent to membership in the topological interior of `K`. -/
@[simp, grind =]
protected theorem mem_interior {K : ConvexCone 𝕜 E} {x : E} :
    x ∈ K.interior ↔ x ∈ _root_.interior (K : Set E) := Iff.rfl

end BundledInterior

end ConvexCone

namespace PointedCone

section AddAbsorption

variable {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- Adding an element of a pointed cone `K` on the right of an interior point of `K` stays in
`interior K`. -/
theorem add_mem_interior_left (K : PointedCone 𝕜 E) {x y : E}
    (hx : x ∈ _root_.interior (K : Set E)) (hy : y ∈ K) :
    x + y ∈ _root_.interior (K : Set E) :=
  (K : ConvexCone 𝕜 E).add_mem_interior_left hx hy

/-- Adding an interior point of a pointed cone `K` on the right of an element of `K` lands in
`interior K`. -/
theorem add_mem_interior_right (K : PointedCone 𝕜 E) {x y : E}
    (hx : x ∈ K) (hy : y ∈ _root_.interior (K : Set E)) :
    x + y ∈ _root_.interior (K : Set E) :=
  (K : ConvexCone 𝕜 E).add_mem_interior_right hx hy

/-- **Closure-interior absorption for pointed cones**: for `x ∈ interior K` and `y ∈ closure K`,
`x + y ∈ interior K`. -/
theorem add_mem_interior_of_mem_closure (K : PointedCone 𝕜 E) {x y : E}
    (hx : x ∈ _root_.interior (K : Set E)) (hy : y ∈ _root_.closure (K : Set E)) :
    x + y ∈ _root_.interior (K : Set E) :=
  (K : ConvexCone 𝕜 E).add_mem_interior_of_mem_closure hx hy

end AddAbsorption

section SMulInterior

variable {𝕜 : Type*} [DivisionRing 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousConstSMul 𝕜 E]

/-- Scaling an interior point of a pointed cone `K` by `c > 0` stays in `interior K`. -/
theorem smul_mem_interior (K : PointedCone 𝕜 E) {c : 𝕜} (hc : 0 < c) {x : E}
    (hx : x ∈ _root_.interior (K : Set E)) :
    c • x ∈ _root_.interior (K : Set E) :=
  (K : ConvexCone 𝕜 E).smul_mem_interior hc hx

end SMulInterior

section BundledInterior

variable {𝕜 : Type*} [DivisionRing 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]

/-- The topological interior of a pointed cone `K` as a bundled `ConvexCone 𝕜 E`. -/
protected def interior (K : PointedCone 𝕜 E) : ConvexCone 𝕜 E :=
  (K : ConvexCone 𝕜 E).interior

/-- Definitional unfolding of `PointedCone.interior`. -/
theorem interior_def (K : PointedCone 𝕜 E) :
    K.interior = (K : ConvexCone 𝕜 E).interior := rfl

/-- The underlying carrier set of `K.interior` is the topological interior of `(K : Set E)`. -/
@[simp, norm_cast]
theorem coe_interior (K : PointedCone 𝕜 E) :
    (K.interior : Set E) = _root_.interior (K : Set E) := rfl

/-- Membership in `K.interior` is equivalent to membership in the topological interior of `K`. -/
@[simp, grind =]
protected theorem mem_interior {K : PointedCone 𝕜 E} {x : E} :
    x ∈ K.interior ↔ x ∈ _root_.interior (K : Set E) := Iff.rfl

end BundledInterior

section RealPerturbation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- **Open line perturbation inside a cone interior**: for `h ∈ interior C` in a topological
`ℝ`-vector space `E` and any direction `v : E`, there exists `ε > 0` such that
`h + t • v ∈ interior C` whenever `|t| < ε`. -/
theorem exists_abs_lt_add_smul_mem_interior (C : PointedCone ℝ E) {h : E}
    (hh : h ∈ _root_.interior (C : Set E)) (v : E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → h + t • v ∈ _root_.interior (C : Set E) := by
  have hcont : Continuous fun t : ℝ ↦ h + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.preimage hcont) 0 (by simpa using hh)
  refine ⟨ε, hε, fun t ht ↦ hball ?_⟩
  simpa [Metric.mem_ball, Real.dist_eq] using ht

/-- **Archimedean cone-interior absorption**: for `h ∈ interior C` and any `v : E`, there exists a
positive natural number `m > 0` such that `(m : ℝ) • h - v ∈ interior C`. -/
theorem exists_nat_pos_smul_sub_mem_interior (C : PointedCone ℝ E) {h : E}
    (hh : h ∈ _root_.interior (C : Set E)) (v : E) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) • h - v ∈ _root_.interior (C : Set E) := by
  obtain ⟨ε, hε, hpert⟩ := C.exists_abs_lt_add_smul_mem_interior hh v
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  let m : ℕ := n + 1
  have hm_pos : 0 < m := Nat.succ_pos n
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_gt : ε⁻¹ < (m : ℝ) := by
    have hle : (n : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    exact hn.trans hle
  have hinv_lt : (m : ℝ)⁻¹ < ε := by
    have h1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    have h2 : 1 < ε * (m : ℝ) := by nlinarith
    have h3 : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hmR_pos.ne'
    nlinarith
  have hmem : h + (-(m : ℝ)⁻¹) • v ∈ _root_.interior (C : Set E) := by
    refine hpert (-(m : ℝ)⁻¹) ?_
    rwa [abs_neg, abs_of_pos (inv_pos.mpr hmR_pos)]
  refine ⟨m, hm_pos, ?_⟩
  have hscaled := C.smul_mem_interior hmR_pos hmem
  rwa [smul_add, smul_smul, mul_neg, mul_inv_cancel₀ hmR_pos.ne', neg_one_smul,
    ← sub_eq_add_neg] at hscaled

/-- For `h ∈ interior C` and any `v : E`, there exists `m > 0` in `ℕ` with `(m : ℝ) • h - v ∈ C`. -/
theorem exists_nat_pos_smul_sub_mem (C : PointedCone ℝ E) {h : E}
    (hh : h ∈ _root_.interior (C : Set E)) (v : E) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) • h - v ∈ C := by
  obtain ⟨m, hm, hmem⟩ := C.exists_nat_pos_smul_sub_mem_interior hh v
  exact ⟨m, hm, interior_subset hmem⟩

end RealPerturbation

end PointedCone

/-! ### Part 2: Positivity Cones on Real Numerical Quotients -/

namespace TauCeti

section AlgebraicPositivityCones

universe u₁ u₂
variable {L : Type u₁} {M : Type u₂} [AddCommGroup L] [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ)

/-- The **effective cone** in `ℝ ⊗[ℤ] LeftNumericalQuotient b` generated as a pointed `ℝ≥0`-cone
by `{1 ⊗ π_L(x) | x ∈ E_eff}`. -/
noncomputable def effectiveCone (E_eff : Set L) :
    PointedCone ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b) :=
  PointedCone.hull ℝ ((fun x ↦ (1 : ℝ) ⊗ₜ[ℤ] leftNumericalQuotientMk b x) '' E_eff)

/-- Definitional unfolding of `TauCeti.effectiveCone`. -/
theorem effectiveCone_def (E_eff : Set L) :
    effectiveCone b E_eff =
      PointedCone.hull ℝ ((fun x ↦ (1 : ℝ) ⊗ₜ[ℤ] leftNumericalQuotientMk b x) '' E_eff) := rfl

/-- The effective cone generated by the empty set is `⊥`. -/
@[simp]
theorem effectiveCone_empty : effectiveCone b (∅ : Set L) = ⊥ := by
  simp [effectiveCone]

/-- Every generator `x ∈ E_eff` maps to an element of `TauCeti.effectiveCone b E_eff`. -/
theorem tmul_leftNumericalQuotientMk_mem_effectiveCone {E_eff : Set L} {x : L} (hx : x ∈ E_eff) :
    (1 : ℝ) ⊗ₜ[ℤ] leftNumericalQuotientMk b x ∈ effectiveCone b E_eff :=
  PointedCone.subset_hull ⟨x, hx, rfl⟩

/-- The **ample cone** in `ℝ ⊗[ℤ] LeftNumericalQuotient b` generated as a strictly positive
`ℝ>0`-convex cone by `{1 ⊗ π_L(x) | x ∈ A_amp}`. -/
noncomputable def ampleCone (A_amp : Set L) :
    ConvexCone ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b) :=
  ConvexCone.hull ℝ ((fun x ↦ (1 : ℝ) ⊗ₜ[ℤ] leftNumericalQuotientMk b x) '' A_amp)

/-- Definitional unfolding of `TauCeti.ampleCone`. -/
theorem ampleCone_def (A_amp : Set L) :
    ampleCone b A_amp =
      ConvexCone.hull ℝ ((fun x ↦ (1 : ℝ) ⊗ₜ[ℤ] leftNumericalQuotientMk b x) '' A_amp) := rfl

/-- The ample cone generated by the empty set is `⊥`. -/
@[simp]
theorem ampleCone_empty : ampleCone b (∅ : Set L) = ⊥ := by
  ext z; simp [ampleCone, ConvexCone.hull]

/-- Every generator `x ∈ A_amp` maps to an element of `TauCeti.ampleCone b A_amp`. -/
theorem tmul_leftNumericalQuotientMk_mem_ampleCone {A_amp : Set L} {x : L} (hx : x ∈ A_amp) :
    (1 : ℝ) ⊗ₜ[ℤ] leftNumericalQuotientMk b x ∈ ampleCone b A_amp :=
  ConvexCone.subset_hull ⟨x, hx, rfl⟩

/-- If every generator in `A_amp` pairs nonnegatively with `S`, then `ampleCone b A_amp` is
contained in `nefCone b S`. -/
theorem ampleCone_subset_nefCone {A_amp : Set L} {S : Set M}
    (h : ∀ x ∈ A_amp, ∀ y ∈ S, 0 ≤ b x y) :
    (ampleCone b A_amp : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) ⊆ nefCone b S := by
  refine ConvexCone.hull_min (C := (nefCone b S).toConvexCone) ?_
  rintro _ ⟨x, hx, rfl⟩
  change (1 : ℝ) ⊗ₜ[ℤ] leftNumericalQuotientMk b x ∈ nefCone b S
  rw [mem_nefCone_iff]
  intro y hy
  rw [realLeftNumericalPairing_tmul_mk, one_mul]
  exact_mod_cast h x hx y hy

end AlgebraicPositivityCones

section TopologicalNefCone

universe u₁ u₂
variable {L : Type u₁} {M : Type u₂} [AddCommGroup L] [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ)
variable [TopologicalSpace (ℝ ⊗[ℤ] LeftNumericalQuotient b)]

/-- When evaluation against each `y ∈ S` is continuous on `ℝ ⊗[ℤ] LeftNumericalQuotient b`, the nef
cone `nefCone b S` is closed. -/
theorem isClosed_nefCone {S : Set M}
    (hcont : ∀ y ∈ S, Continuous fun z ↦ realLeftNumericalPairing b z y) :
    IsClosed (nefCone b S : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) := by
  have heq : (nefCone b S : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) =
      ⋂ y ∈ S, (fun z ↦ realLeftNumericalPairing b z y) ⁻¹' Set.Ici (0 : ℝ) := by
    ext z; simp [mem_nefCone_iff]
  rw [heq]
  exact isClosed_biInter fun y hy ↦ isClosed_Ici.preimage (hcont y hy)

/-- Under nonnegative pairing on generators and pointwise continuity of evaluation against `S`, the
closure of `ampleCone b A_amp` is contained in `nefCone b S`. -/
theorem closure_ampleCone_subset_nefCone {A_amp : Set L} {S : Set M}
    (h : ∀ x ∈ A_amp, ∀ y ∈ S, 0 ≤ b x y)
    (hcont : ∀ y ∈ S, Continuous fun z ↦ realLeftNumericalPairing b z y) :
    closure (ampleCone b A_amp : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) ⊆ nefCone b S :=
  closure_minimal (ampleCone_subset_nefCone b h) (isClosed_nefCone b hcont)

end TopologicalNefCone

section PseudoeffectiveAndBigCones

universe u₁ u₂
variable {L : Type u₁} {M : Type u₂} [AddCommGroup L] [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ)

section Pseudoeffective

variable [TopologicalSpace (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
  [ContinuousAdd (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
  [ContinuousConstSMul ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b)]

/-- The **pseudoeffective cone** in `ℝ ⊗[ℤ] LeftNumericalQuotient b`, defined as the pointed-cone
closure of `TauCeti.effectiveCone b E_eff`. -/
noncomputable def pseudoeffectiveCone (E_eff : Set L) :
    PointedCone ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b) :=
  (effectiveCone b E_eff).closure

/-- Definitional unfolding of `TauCeti.pseudoeffectiveCone`. -/
theorem pseudoeffectiveCone_def (E_eff : Set L) :
    pseudoeffectiveCone b E_eff = (effectiveCone b E_eff).closure := rfl

/-- The carrier set of `pseudoeffectiveCone b E_eff` is the topological closure of
`effectiveCone b E_eff`. -/
@[simp, norm_cast]
theorem coe_pseudoeffectiveCone (E_eff : Set L) :
    (pseudoeffectiveCone b E_eff : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) =
      closure (effectiveCone b E_eff : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) := rfl

/-- Membership in `pseudoeffectiveCone b E_eff` is membership in the closure of
`effectiveCone b E_eff`. -/
@[simp, grind =]
theorem mem_pseudoeffectiveCone_iff {E_eff : Set L} {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} :
    z ∈ pseudoeffectiveCone b E_eff ↔
      z ∈ closure (effectiveCone b E_eff : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) := Iff.rfl

/-- The effective cone is contained in the pseudoeffective cone. -/
theorem effectiveCone_le_pseudoeffectiveCone (E_eff : Set L) :
    effectiveCone b E_eff ≤ pseudoeffectiveCone b E_eff :=
  subset_closure

end Pseudoeffective

section Big

variable [TopologicalSpace (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
  [IsTopologicalAddGroup (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
  [ContinuousConstSMul ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b)]

/-- The **big cone** in `ℝ ⊗[ℤ] LeftNumericalQuotient b`, defined as the interior convex cone of
`TauCeti.effectiveCone b E_eff`. -/
noncomputable def bigCone (E_eff : Set L) :
    ConvexCone ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b) :=
  (effectiveCone b E_eff).interior

/-- Definitional unfolding of `TauCeti.bigCone`. -/
theorem bigCone_def (E_eff : Set L) :
    bigCone b E_eff = (effectiveCone b E_eff).interior := rfl

/-- The carrier set of `bigCone b E_eff` is the topological interior of
`effectiveCone b E_eff`. -/
@[simp, norm_cast]
theorem coe_bigCone (E_eff : Set L) :
    (bigCone b E_eff : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) =
      interior (effectiveCone b E_eff : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) := rfl

/-- Membership in `bigCone b E_eff` is membership in the interior of `effectiveCone b E_eff`. -/
@[simp, grind =]
theorem mem_bigCone_iff {E_eff : Set L} {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} :
    z ∈ bigCone b E_eff ↔
      z ∈ interior (effectiveCone b E_eff : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) := Iff.rfl

/-- The big cone is contained in the effective cone. -/
theorem bigCone_subset_effectiveCone (E_eff : Set L) :
    (bigCone b E_eff : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) ⊆ effectiveCone b E_eff :=
  interior_subset

/-- **Big-plus-pseudoeffective absorption**: adding a pseudoeffective class to a big class yields a
big class. -/
theorem add_mem_bigCone_of_mem_pseudoeffectiveCone {E_eff : Set L}
    {x y : ℝ ⊗[ℤ] LeftNumericalQuotient b}
    (hx : x ∈ bigCone b E_eff) (hy : y ∈ pseudoeffectiveCone b E_eff) :
    x + y ∈ bigCone b E_eff :=
  (effectiveCone b E_eff).add_mem_interior_of_mem_closure hx hy

end Big

end PseudoeffectiveAndBigCones

end TauCeti

/-! ### Part 3: Line-Bundle Classes with Nonzero Global Sections -/

section NonzeroGlobalSections

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- On an integral scheme `X`, every nonzero global section `s ∈ Γ(L, ⊤)` of an invertible sheaf `L`
is nonvanishing at the generic point `genericPoint X`. -/
theorem genericPoint_mem_nonvanishingLocus_of_ne_zero {X : Scheme.{u}} [IsIntegral X]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    genericPoint X ∈ L.obj.nonvanishingLocus s := by
  obtain ⟨D, ⟨e⟩⟩ := TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.exists_nonempty_iso_sheaf L
  have hes : e.hom.app ⊤ s ≠ 0 := fun h0 ↦ hs <|
    (congr($(e.hom_inv_id).app ⊤ s)).symm.trans ((congrArg (e.inv.app ⊤) h0).trans (map_zero _))
  rw [← nonvanishingLocus_hom_app e s, ← D.trivialOpen_divOfSection hes]
  exact (D.divOfSection hes).genericPoint_mem_trivialOpen

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

section ArbitraryScheme

variable {X : Scheme.{u}}

/-- A line-bundle class `a ∈ Pic(X)` **admits a nonzero global section** if some invertible sheaf
representing `a` has a nonzero global section over `⊤`. -/
def HasNonzeroSection (a : LineBundleClass X) : Prop :=
  ∃ L : InvertibleSheaf X, LineBundleClass.mk L = a ∧ ∃ s : Γ(L.obj, ⊤), s ≠ 0

/-- Definitional unfolding of `LineBundleClass.HasNonzeroSection`. -/
theorem hasNonzeroSection_def (a : LineBundleClass X) :
    a.HasNonzeroSection =
      (∃ L : InvertibleSheaf X, LineBundleClass.mk L = a ∧ ∃ s : Γ(L.obj, ⊤), s ≠ 0) := rfl

/-- Characterization of `LineBundleClass.HasNonzeroSection` via a representing invertible sheaf. -/
@[grind =]
theorem hasNonzeroSection_iff {a : LineBundleClass X} :
    a.HasNonzeroSection ↔
      ∃ L : InvertibleSheaf X, LineBundleClass.mk L = a ∧ ∃ s : Γ(L.obj, ⊤), s ≠ 0 := Iff.rfl

/-- The class `mk L` admits a nonzero global section iff `L` admits a nonzero global section. -/
@[simp, grind =]
theorem hasNonzeroSection_mk {L : InvertibleSheaf X} :
    (mk L).HasNonzeroSection ↔ ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
  rw [hasNonzeroSection_iff]
  refine ⟨?_, fun h ↦ ⟨L, rfl, h⟩⟩
  rintro ⟨K, hKL, s, hs⟩
  obtain ⟨e⟩ := mk_eq_mk_iff.mp hKL
  refine ⟨e.hom.app ⊤ s, fun h0 ↦ hs ?_⟩
  have hinv : e.inv.app ⊤ (e.hom.app ⊤ s) = s := congr($(e.hom_inv_id).app ⊤ s)
  exact hinv.symm.trans ((congrArg (e.inv.app ⊤) h0).trans (map_zero _))

end ArbitraryScheme

section IntegralScheme

variable {X : Scheme.{u}} [IsIntegral X]

/-- On an integral scheme `X`, the trivial Picard class `1 = [𝒪_X]` admits a nonzero global
section. -/
@[simp]
theorem hasNonzeroSection_one : (1 : LineBundleClass X).HasNonzeroSection := by
  let U : InvertibleSheaf X := ⟨SheafOfModules.unit X.ringCatSheaf, inferInstance⟩
  have hU : mk U = 1 := mk_eq_one_iff.mpr ⟨Iso.refl _⟩
  rw [← hU, hasNonzeroSection_mk]
  let oneSec : Γ(U.obj, ⊤) := (1 : Γ(X, ⊤))
  refine ⟨oneSec, fun h0 ↦ ?_⟩
  have htop : U.obj.nonvanishingLocus oneSec = ⊤ :=
    (Scheme.Modules.nonvanishingLocus_unit oneSec).trans X.basicOpen_one
  have hmem : genericPoint X ∈ U.obj.nonvanishingLocus oneSec :=
    htop.symm ▸ Opens.mem_top (genericPoint X)
  rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hmem
  exact hmem

/-- On an integral scheme `X`, `LineBundleClass.HasNonzeroSection` is closed under multiplication
in `Pic(X)`. -/
theorem HasNonzeroSection.mul {a b : LineBundleClass X}
    (ha : a.HasNonzeroSection) (hb : b.HasNonzeroSection) :
    (a * b).HasNonzeroSection := by
  obtain ⟨L, rfl, s, hs⟩ := ha
  obtain ⟨K, rfl, t, ht⟩ := hb
  rw [← mk_tensorProduct, hasNonzeroSection_mk]
  refine ⟨InvertibleSheaf.tmulSection L K ⊤ s t, fun h0 ↦ ?_⟩
  have hmem : genericPoint X ∈
      (InvertibleSheaf.tensorProduct L K).obj.nonvanishingLocus
        (InvertibleSheaf.tmulSection L K ⊤ s t) := by
    rw [InvertibleSheaf.nonvanishingLocus_tmulSection]
    exact ⟨Scheme.Modules.genericPoint_mem_nonvanishingLocus_of_ne_zero L hs,
      Scheme.Modules.genericPoint_mem_nonvanishingLocus_of_ne_zero K ht⟩
  rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hmem
  exact hmem

/-- On an integral scheme `X`, `LineBundleClass.HasNonzeroSection` is closed under natural-number
powers `a ^ n`. -/
theorem HasNonzeroSection.pow {a : LineBundleClass X} (ha : a.HasNonzeroSection) (n : ℕ) :
    (a ^ n).HasNonzeroSection := by
  induction n with
  | zero => rw [pow_zero]; exact hasNonzeroSection_one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

end IntegralScheme

end TauCeti.AlgebraicGeometry.LineBundleClass

end NonzeroGlobalSections

/-! ### Part 4: Kleiman's Positivity Criterion for Dual Cones with Compact Base -/

namespace PointedCone

section KleimanCriterion

variable {E F : Type*}
variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]

/-- **Kleiman's positivity criterion for dual cones with a compact radial slice**: if `p` is a
jointly continuous bilinear pairing `E × F → ℝ` separating nonzero elements of a pointed cone
`K ⊆ F`, and `B ⊆ K \ {0}` is a compact cross-section slicing every nonzero ray of `K`, then `x`
lies in the interior of `PointedCone.dual p.flip K` if and only if `p x γ > 0` for all nonzero
`γ ∈ K`. -/
theorem mem_interior_dual_flip_iff (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hp_cont : Continuous fun q : E × F ↦ p q.1 q.2)
    (K : PointedCone ℝ F)
    (hp_sep : ∀ γ ∈ K, γ ≠ 0 → ∃ y : E, p y γ ≠ 0)
    {B : Set F} (hB_comp : IsCompact B)
    (hB_sub : ∀ b ∈ B, b ∈ K ∧ b ≠ 0)
    (hB_slice : ∀ γ ∈ K, γ ≠ 0 → ∃ c : ℝ, 0 < c ∧ c • γ ∈ B)
    (x : E) :
    x ∈ _root_.interior (PointedCone.dual p.flip (K : Set F) : Set E) ↔
      ∀ γ ∈ K, γ ≠ 0 → 0 < p x γ := by
  constructor
  · intro hx γ hγK hγ0
    have hnonneg : 0 ≤ p x γ := PointedCone.mem_dual.mp (interior_subset hx) hγK
    by_contra hnotpos
    have hzero : p x γ = 0 := le_antisymm (not_lt.mp hnotpos) hnonneg
    obtain ⟨y₀, hy₀⟩ := hp_sep γ hγK hγ0
    let y : E := if 0 < p y₀ γ then -y₀ else y₀
    have hy_neg : p y γ < 0 := by
      by_cases h : 0 < p y₀ γ
      · simp only [y, h, ↓reduceIte, map_neg, LinearMap.neg_apply, Left.neg_neg_iff]
      · simp only [y, h, ↓reduceIte]
        exact lt_of_le_of_ne (not_lt.mp h) hy₀
    obtain ⟨ε, hε, hpert⟩ :=
      (PointedCone.dual p.flip (K : Set F)).exists_abs_lt_add_smul_mem_interior hx y
    have ht_pos : 0 < ε / 2 := half_pos hε
    have ht_abs : |ε / 2| < ε := by
      rw [abs_of_pos ht_pos]
      exact half_lt_self hε
    have hmem : x + (ε / 2) • y ∈ PointedCone.dual p.flip (K : Set F) :=
      interior_subset (hpert (ε / 2) ht_abs)
    have geval : 0 ≤ p (x + (ε / 2) • y) γ := PointedCone.mem_dual.mp hmem hγK
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hzero, zero_add] at geval
    exact (not_le_of_gt (mul_neg_of_pos_of_neg ht_pos hy_neg)) geval
  · intro hpos
    have hopen_pos : IsOpen ((fun q : E × F ↦ p q.1 q.2) ⁻¹' Set.Ioi (0 : ℝ)) :=
      isOpen_Ioi.preimage hp_cont
    have hex_nbhd : ∀ b : B, ∃ (U : Set E) (V : Set F),
        IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ b.1 ∈ V ∧
          U ×ˢ V ⊆ (fun q : E × F ↦ p q.1 q.2) ⁻¹' Set.Ioi (0 : ℝ) := fun b ↦
      isOpen_prod_iff.mp hopen_pos x b.1
        (hpos b.1 (hB_sub b.1 b.2).1 (hB_sub b.1 b.2).2)
    choose U V hU_open hV_open hxU hbV hUV using hex_nbhd
    obtain ⟨t, ht⟩ := hB_comp.elim_finite_subcover V hV_open fun b hb ↦
      Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hbV ⟨b, hb⟩⟩
    refine mem_interior.mpr ⟨⋂ i ∈ t, U i, ?_, isOpen_biInter_finset fun i _ ↦ hU_open i,
      Set.mem_iInter₂.mpr fun i _ ↦ hxU i⟩
    intro x' hx'
    rw [SetLike.mem_coe, PointedCone.mem_dual]
    intro γ hγK
    rw [LinearMap.flip_apply]
    by_cases hγ0 : γ = 0
    · subst hγ0; simp
    · obtain ⟨c, hc_pos, hcB⟩ := hB_slice γ hγK hγ0
      obtain ⟨i, hit, hciV⟩ := Set.mem_iUnion₂.mp (ht hcB)
      have hx'U : x' ∈ U i := Set.mem_iInter₂.mp hx' i hit
      have hpos_c : 0 < p x' (c • γ) :=
        Set.mem_Ioi.mp (Set.mem_preimage.mp (hUV i (Set.mk_mem_prod hx'U hciV)))
      rw [map_smul, smul_eq_mul] at hpos_c
      exact ((pos_iff_pos_of_mul_pos hpos_c).mp hc_pos).le

end KleimanCriterion

end PointedCone

namespace TauCeti

section NefConeKleiman

universe u₁ u₂
variable {L : Type u₁} {M : Type u₂} [AddCommGroup L] [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ)
variable [TopologicalSpace (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
  [IsTopologicalAddGroup (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
  [ContinuousSMul ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b)]

/-- Specialization of Kleiman's criterion (`PointedCone.mem_interior_dual_flip_iff`) to
`TauCeti.nefCone b S` whenever `nefCone b S = PointedCone.dual p.flip K`. -/
theorem mem_interior_nefCone_iff_of_eq_dual {F : Type*} [AddCommMonoid F] [Module ℝ F]
    [TopologicalSpace F] {S : Set M} (p : (ℝ ⊗[ℤ] LeftNumericalQuotient b) →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {K : PointedCone ℝ F}
    (hnef : nefCone b S = PointedCone.dual p.flip (K : Set F))
    (hp_cont : Continuous fun q : (ℝ ⊗[ℤ] LeftNumericalQuotient b) × F ↦ p q.1 q.2)
    (hp_sep : ∀ γ ∈ K, γ ≠ 0 → ∃ y : ℝ ⊗[ℤ] LeftNumericalQuotient b, p y γ ≠ 0)
    {B : Set F} (hB_comp : IsCompact B)
    (hB_sub : ∀ w ∈ B, w ∈ K ∧ w ≠ 0)
    (hB_slice : ∀ γ ∈ K, γ ≠ 0 → ∃ c : ℝ, 0 < c ∧ c • γ ∈ B)
    (x : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    x ∈ interior (nefCone b S : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) ↔
      ∀ γ ∈ K, γ ≠ 0 → 0 < p x γ := by
  rw [hnef]
  exact PointedCone.mem_interior_dual_flip_iff p hp_cont K hp_sep hB_comp hB_sub hB_slice x

/-- **Kleiman's criterion on `TauCeti.nefCone` and `TauCeti.moriCone`**: when the scalar-extended
numerical pairing is jointly continuous and `moriCone b S` admits a compact radial cross-section
`B`, `x` lies in `interior (nefCone b S)` iff `x` pairs strictly positively with every nonzero
`γ ∈ moriCone b S`. -/
theorem mem_interior_nefCone_iff
    [TopologicalSpace (ℝ ⊗[ℤ] RightNumericalQuotient b)] {S : Set M}
    (hp_cont : Continuous fun q :
      (ℝ ⊗[ℤ] LeftNumericalQuotient b) × (ℝ ⊗[ℤ] RightNumericalQuotient b) ↦
        (numericalPairing b).baseChangePairing ℝ q.1 q.2)
    {B : Set (ℝ ⊗[ℤ] RightNumericalQuotient b)} (hB_comp : IsCompact B)
    (hB_sub : ∀ w ∈ B, w ∈ moriCone b S ∧ w ≠ 0)
    (hB_slice : ∀ γ ∈ moriCone b S, γ ≠ 0 → ∃ c : ℝ, 0 < c ∧ c • γ ∈ B)
    (x : ℝ ⊗[ℤ] LeftNumericalQuotient b) :
    x ∈ interior (nefCone b S : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) ↔
      ∀ γ ∈ moriCone b S, γ ≠ 0 → 0 < (numericalPairing b).baseChangePairing ℝ x γ := by
  refine mem_interior_nefCone_iff_of_eq_dual b ((numericalPairing b).baseChangePairing ℝ)
    (nefCone_eq_dual_moriCone b S) hp_cont (fun γ _ hγ0 ↦ ?_) hB_comp hB_sub hB_slice x
  by_contra hsep
  push Not at hsep
  exact hγ0 ((baseChangePairing_numericalPairing_real_nondegenerate b).2 γ hsep)

end NefConeKleiman

end TauCeti

/-! ### Part 5: Domain-Authentic `[Nontrivial]` Positivity Cone Witnesses -/

section QuadrantWitnesses

namespace PointedCone

/-- Standard dot-product `ℝ`-bilinear pairing `(x, y) ↦ x 0 * y 0 + x 1 * y 1` on `Fin 2 → ℝ`. -/
def finTwoDotPairing : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : Fin 2 → ℝ ↦ x 0 * y 0 + x 1 * y 1)
    (fun x₁ x₂ y ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `PointedCone.finTwoDotPairing`. -/
theorem finTwoDotPairing_def :
    finTwoDotPairing =
      LinearMap.mk₂ ℝ (fun x y : Fin 2 → ℝ ↦ x 0 * y 0 + x 1 * y 1)
        (fun x₁ x₂ y ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun x y₁ y₂ ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) := rfl

/-- Evaluation of `PointedCone.finTwoDotPairing` on coordinate vectors in `Fin 2 → ℝ`. -/
@[simp, grind =]
theorem finTwoDotPairing_apply (x y : Fin 2 → ℝ) :
    finTwoDotPairing x y = x 0 * y 0 + x 1 * y 1 := rfl

/-- Evaluation of the flipped dot pairing `PointedCone.finTwoDotPairing.flip` on `Fin 2 → ℝ`. -/
@[simp, grind =]
theorem finTwoDotPairing_flip_apply (y x : Fin 2 → ℝ) :
    finTwoDotPairing.flip y x = x 0 * y 0 + x 1 * y 1 := rfl

private theorem continuous_finTwoDotPairing :
    Continuous fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ finTwoDotPairing q.1 q.2 := by
  simp only [finTwoDotPairing_apply]
  exact (((continuous_apply 0).comp continuous_fst).mul
    ((continuous_apply 0).comp continuous_snd)).add
    (((continuous_apply 1).comp continuous_fst).mul
      ((continuous_apply 1).comp continuous_snd))

/-- The compact unit-sum simplex slice `{(y₀, y₁) | 0 ≤ y₀ ∧ 0 ≤ y₁ ∧ y₀ + y₁ = 1}` of the first
quadrant `PointedCone.positive ℝ (Fin 2 → ℝ)`. -/
def finTwoSimplexSlice : Set (Fin 2 → ℝ) :=
  {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1}

/-- Definitional unfolding of `PointedCone.finTwoSimplexSlice`. -/
theorem finTwoSimplexSlice_def :
    finTwoSimplexSlice = {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1} := rfl

/-- Membership characterization for `PointedCone.finTwoSimplexSlice`. -/
@[grind =]
theorem mem_finTwoSimplexSlice_iff {y : Fin 2 → ℝ} :
    y ∈ finTwoSimplexSlice ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1 := Iff.rfl

/-- `PointedCone.finTwoSimplexSlice` is compact in `Fin 2 → ℝ`. -/
theorem isCompact_finTwoSimplexSlice : IsCompact finTwoSimplexSlice := by
  let seg : ℝ → (Fin 2 → ℝ) := fun t ↦ ![t, 1 - t]
  have hcont : Continuous seg := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  have himg : seg '' Set.Icc (0 : ℝ) 1 = finTwoSimplexSlice := by
    ext y
    simp only [Set.mem_image, Set.mem_Icc, mem_finTwoSimplexSlice_iff]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨ht0, sub_nonneg.mpr ht1, by simp [seg]⟩
    · rintro ⟨hy0, hy1, hsum⟩
      refine ⟨y 0, ⟨hy0, by linarith⟩, ?_⟩
      ext i
      fin_cases i
      · simp [seg]
      · simp [seg]; linarith
  rw [← himg]
  exact isCompact_Icc.image hcont

/-- Every element of `PointedCone.finTwoSimplexSlice` is a nonzero point of the first quadrant
`PointedCone.positive ℝ (Fin 2 → ℝ)`. -/
theorem finTwoSimplexSlice_sub_positive {b : Fin 2 → ℝ} (hb : b ∈ finTwoSimplexSlice) :
    b ∈ PointedCone.positive ℝ (Fin 2 → ℝ) ∧ b ≠ 0 := by
  rcases mem_finTwoSimplexSlice_iff.mp hb with ⟨hb0, hb1, hsum⟩
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rw [mem_positive]; intro i; fin_cases i <;> assumption
  · simp [h0] at hsum

/-- `PointedCone.finTwoSimplexSlice` radially slices every nonzero ray of
`PointedCone.positive ℝ (Fin 2 → ℝ)`. -/
theorem finTwoSimplexSlice_slices_positive {γ : Fin 2 → ℝ}
    (hγ : γ ∈ PointedCone.positive ℝ (Fin 2 → ℝ)) (hγ0 : γ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ c • γ ∈ finTwoSimplexSlice := by
  have h0 : 0 ≤ γ 0 := hγ 0
  have h1 : 0 ≤ γ 1 := hγ 1
  have hsum_pos : 0 < γ 0 + γ 1 := by
    by_contra hle
    have hz0 : γ 0 = 0 := by linarith
    have hz1 : γ 1 = 0 := by linarith
    refine hγ0 ?_
    ext i; fin_cases i <;> simp [hz0, hz1]
  refine ⟨(γ 0 + γ 1)⁻¹, inv_pos.mpr hsum_pos, ?_⟩
  rw [mem_finTwoSimplexSlice_iff]
  refine ⟨mul_nonneg (inv_nonneg.mpr hsum_pos.le) h0,
    mul_nonneg (inv_nonneg.mpr hsum_pos.le) h1, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, inv_mul_cancel₀ hsum_pos.ne']

private theorem finTwoDotPairing_separates :
    ∀ γ ∈ PointedCone.positive ℝ (Fin 2 → ℝ), γ ≠ 0 →
      ∃ y : Fin 2 → ℝ, finTwoDotPairing y γ ≠ 0 := by
  intro γ _ hγ0
  refine ⟨γ, fun h ↦ hγ0 ?_⟩
  rw [finTwoDotPairing_apply] at h
  have h0 : γ 0 = 0 := by nlinarith [sq_nonneg (γ 0), sq_nonneg (γ 1)]
  have h1 : γ 1 = 0 := by nlinarith [sq_nonneg (γ 0), sq_nonneg (γ 1)]
  ext i; fin_cases i <;> simp [h0, h1]

/-- Positive Kleiman interior witness on `Fin 2 → ℝ`: `(1, 1)` lies in the interior of the dual
cone of the first quadrant `PointedCone.positive ℝ (Fin 2 → ℝ)`. -/
theorem one_one_mem_interior_dual_positive :
    (![1, 1] : Fin 2 → ℝ) ∈
      _root_.interior (PointedCone.dual finTwoDotPairing.flip
        (PointedCone.positive ℝ (Fin 2 → ℝ) : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) := by
  rw [mem_interior_dual_flip_iff finTwoDotPairing continuous_finTwoDotPairing
    (PointedCone.positive ℝ (Fin 2 → ℝ)) finTwoDotPairing_separates
    isCompact_finTwoSimplexSlice (fun _ hb ↦ finTwoSimplexSlice_sub_positive hb)
    (fun _ hγ hγ0 ↦ finTwoSimplexSlice_slices_positive hγ hγ0)]
  intro γ hγ hγ0
  obtain ⟨c, hc, hcB⟩ := finTwoSimplexSlice_slices_positive hγ hγ0
  have hsum : c * (γ 0 + γ 1) = 1 := by
    have h := (mem_finTwoSimplexSlice_iff.mp hcB).2.2
    simpa only [Pi.smul_apply, smul_eq_mul, ← mul_add] using h
  have hpos : 0 < γ 0 + γ 1 := by nlinarith
  simpa [finTwoDotPairing_apply] using hpos

/-- Boundary witness on `Fin 2 → ℝ`: `(1, 0)` lies in the dual cone of the first quadrant. -/
theorem one_zero_mem_dual_positive :
    (![1, 0] : Fin 2 → ℝ) ∈
      PointedCone.dual finTwoDotPairing.flip
        (PointedCone.positive ℝ (Fin 2 → ℝ) : Set (Fin 2 → ℝ)) := by
  rw [mem_dual]
  intro γ hγ
  simpa [finTwoDotPairing_flip_apply] using hγ 0

/-- Negative Kleiman interior witness on `Fin 2 → ℝ`: `(1, 0)` does not lie in the interior of the
dual cone of the first quadrant. -/
theorem one_zero_notMem_interior_dual_positive :
    (![1, 0] : Fin 2 → ℝ) ∉
      _root_.interior (PointedCone.dual finTwoDotPairing.flip
        (PointedCone.positive ℝ (Fin 2 → ℝ) : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) := by
  rw [mem_interior_dual_flip_iff finTwoDotPairing continuous_finTwoDotPairing
    (PointedCone.positive ℝ (Fin 2 → ℝ)) finTwoDotPairing_separates
    isCompact_finTwoSimplexSlice (fun _ hb ↦ finTwoSimplexSlice_sub_positive hb)
    (fun _ hγ hγ0 ↦ finTwoSimplexSlice_slices_positive hγ hγ0)]
  intro h
  have he1_mem : (![0, 1] : Fin 2 → ℝ) ∈ PointedCone.positive ℝ (Fin 2 → ℝ) := by
    rw [mem_positive]; intro i; fin_cases i <;> norm_num
  have he1_ne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 : (![0, 1] : Fin 2 → ℝ) 1 = 0 := congrFun h0 1
    norm_num at h1
  have hpos := h (![0, 1] : Fin 2 → ℝ) he1_mem he1_ne
  norm_num [finTwoDotPairing_apply] at hpos

end PointedCone

end QuadrantWitnesses

section ProjectiveLineWitnesses

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- Over any field `K`, `[𝒪(1)]` on `projectiveLine K` is ample. -/
theorem isAmple_twistingSheaf_one_projectiveLine (K : Type u) [Field K] :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) (1 : ℤ),
        inferInstance⟩ : InvertibleSheaf (projectiveLine K))).IsAmple :=
  TauCeti.SymmetricAlgebra.isAmple_twistingSheaf K (Fin 2 → K) (n := 1) Nat.one_pos

/-- Over any field `K`, `[𝒪(1)]` on `projectiveLine K` admits a nonzero global section. -/
theorem hasNonzeroSection_twistingSheaf_one_projectiveLine (K : Type u) [Field K] :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) (1 : ℤ),
        inferInstance⟩ : InvertibleSheaf (projectiveLine K))).HasNonzeroSection := by
  rw [LineBundleClass.hasNonzeroSection_mk]
  let c₀ : SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) 1 :=
    ⟨projectiveLine.coord K 0, projectiveLine.coord_mem K 0⟩
  have hc₀ : c₀ ≠ 0 := fun h0 ↦ one_ne_zero <|
    (projectiveLine.dehomogenize_coord_self K 0).symm.trans <|
      (congrArg (projectiveLine.dehomogenize K 0) (congrArg Subtype.val h0)).trans (map_zero _)
  let e := TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop
    1 (Pi.basisFun K (Fin 2))
  exact ⟨e c₀, (map_ne_zero_iff e e.injective).mpr hc₀⟩

/-- Over any field `K`, `[𝒪(-1)]` on `projectiveLine K` admits no nonzero global section. -/
theorem not_hasNonzeroSection_twistingSheaf_neg_one_projectiveLine (K : Type u) [Field K] :
    ¬ (LineBundleClass.mk
      (⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) (-1 : ℤ),
        inferInstance⟩ : InvertibleSheaf (projectiveLine K))).HasNonzeroSection := by
  rw [LineBundleClass.hasNonzeroSection_mk]
  rintro ⟨s, hs⟩
  exact hs (TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg (n := -1) (by omega)
    (Pi.basisFun K (Fin 2)) s)

/-- Positive non-vacuity witness on `projectiveLine ℚ` for `LineBundleClass.HasNonzeroSection`. -/
theorem exists_hasNonzeroSection_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ), a.HasNonzeroSection :=
  ⟨_, hasNonzeroSection_twistingSheaf_one_projectiveLine ℚ⟩

/-- Negative non-tautology witness on `projectiveLine ℚ` for `LineBundleClass.HasNonzeroSection`. -/
theorem exists_not_hasNonzeroSection_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ), ¬ a.HasNonzeroSection :=
  ⟨_, not_hasNonzeroSection_twistingSheaf_neg_one_projectiveLine ℚ⟩

end TauCeti.AlgebraicGeometry

end ProjectiveLineWitnesses

end
