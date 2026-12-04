/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.FenchelIntrinsic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Partial Concave Conjugates and the Ben-Tal–den Hertog–Vial Robust Reformulation

For a real-valued concave function `h : E → ℝ` on a convex domain `domA : Set E` and a bilinear
pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`, the partial concave conjugate is
`h_*(v) := ⨅ y ∈ domA, ((B y v - h y : ℝ) : EReal)`. Applying finite-dimensional
Fenchel–Rockafellar strong duality under relative-interior qualification
(`Convex.fenchel_rockafellar_duality_intrinsicInterior`) to the indicator of an affine image
`U = {u₀ + A ζ | ζ ∈ Z}` and the extended convex negative `-h + δ_domA` yields the exact
Ben-Tal–den Hertog–Vial concave robust counterpart reformulation
(`VariationalAnalysis.iSup_le_iff_exists_concaveConjugate_le`) and its coordinate matrix
specialization (`VariationalAnalysis.pi_iSup_le_iff_exists_concaveConjugate_le`).

## Main declarations

* `VariationalAnalysis.concaveConjugate`: the partial concave conjugate
  `⨅ y ∈ domA, ((B y v - h y : ℝ) : EReal)` with `_def`, `_apply`, `_le`, `le_..._iff`,
  `_ne_top_of_nonempty`, `neg_concaveConjugate_eq_fenchelConjugate`, and
  `concaveConjugate_linear_univ`.
* `VariationalAnalysis.iSup_le_iff_exists_concaveConjugate_le`: general finite-dimensional
  Ben-Tal–den Hertog–Vial concave robust reformulation under
  `(intrinsicInterior ℝ U ∩ intrinsicInterior ℝ domA).Nonempty`.
* `VariationalAnalysis.pi_iSup_le_iff_exists_concaveConjugate_le`: coordinate Euclidean / matrix
  form on `ι → ℝ` and `κ → ℝ` (`[Fintype ι] [Fintype κ]`, in particular `Fin L → ℝ` and
  `Fin K → ℝ`) using `VariationalAnalysis.supportFun (piDotPairing κ) Z (Aᵀ *ᵥ v)` and
  `concaveConjugate (piDotPairing ι) h domA v`.
* `VariationalAnalysis.exists_not_iSup_le_iff_without_intrinsicInterior_inter`: sharpness
  counterexample showing the relative-interior intersection condition is essential even when
  `u₀ ∈ intrinsicInterior ℝ U` and `U ⊆ domA`.
-/

public section

open Set
open scoped Matrix Pointwise

open Convex TauCeti

namespace VariationalAnalysis

/-! ### Partial concave conjugate -/

section ConcaveConjugate

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The partial concave conjugate of `h : E → ℝ` restricted to `domA : Set E` with respect to a
bilinear pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`: `⨅ y ∈ domA, ((B y v - h y : ℝ) : EReal)`. -/
noncomputable def concaveConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ) (domA : Set E)
    (v : F) : EReal :=
  ⨅ y ∈ domA, ((B y v - h y : ℝ) : EReal)

/-- Definitional unfolding of `VariationalAnalysis.concaveConjugate`. -/
theorem concaveConjugate_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ) (domA : Set E) :
    concaveConjugate B h domA = fun v ↦ ⨅ y ∈ domA, ((B y v - h y : ℝ) : EReal) := (rfl)

/-- Pointwise evaluation formula for `VariationalAnalysis.concaveConjugate`. -/
theorem concaveConjugate_apply (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ) (domA : Set E) (v : F) :
    concaveConjugate B h domA v = ⨅ y ∈ domA, ((B y v - h y : ℝ) : EReal) := (rfl)

/-- On an empty domain, the partial concave conjugate evaluates to `⊤`. -/
@[simp, grind =] theorem concaveConjugate_empty (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ) (v : F) :
    concaveConjugate B h ∅ v = ⊤ := by
  simp [concaveConjugate_apply]

/-- Every point `y ∈ domA` bounds `concaveConjugate B h domA v` from above. -/
theorem concaveConjugate_le (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ) {domA : Set E} {y : E}
    (hy : y ∈ domA) (v : F) :
    concaveConjugate B h domA v ≤ ((B y v - h y : ℝ) : EReal) :=
  iInf₂_le y hy

/-- Lower-bound characterization for `VariationalAnalysis.concaveConjugate`:
`a ≤ concaveConjugate B h domA v` if and only if `a ≤ B y v - h y` for all `y ∈ domA`. -/
theorem le_concaveConjugate_iff (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {h : E → ℝ} {domA : Set E} {v : F}
    {a : EReal} :
    a ≤ concaveConjugate B h domA v ↔ ∀ y ∈ domA, a ≤ ((B y v - h y : ℝ) : EReal) :=
  le_iInf₂_iff

/-- Whenever `domA` is nonempty, `concaveConjugate B h domA v` never takes the value `⊤`. -/
theorem concaveConjugate_ne_top_of_nonempty (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ)
    {domA : Set E} (hdom : domA.Nonempty) (v : F) :
    concaveConjugate B h domA v ≠ ⊤ := by
  obtain ⟨y, hy⟩ := hdom
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (concaveConjugate_le B h hy v)

/-- On `Set.univ` for the linear function `y ↦ B y l`, the partial concave conjugate equals `0`
when `v = l`. -/
theorem concaveConjugate_linear_univ_self (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (l : F) :
    concaveConjugate B (fun y ↦ B y l) Set.univ l = 0 := by
  rw [concaveConjugate_apply]
  refine le_antisymm ?_ (le_iInf₂_iff.2 fun y _ ↦ by simp)
  exact le_trans (iInf₂_le (0 : E) (mem_univ (0 : E))) (by simp)

/-- On `Set.univ` for the linear function `y ↦ B y l`, `concaveConjugate ≠ ⊥` iff `B y v = B y l`
for all `y : E`. -/
theorem concaveConjugate_linear_univ_ne_bot_iff_forall (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (l v : F) :
    concaveConjugate B (fun y ↦ B y l) Set.univ v ≠ ⊥ ↔ ∀ y : E, B y v = B y l := by
  constructor
  · intro hne y
    by_contra hne_y
    have hbot : concaveConjugate B (fun y ↦ B y l) Set.univ v = ⊥ := by
      rw [eq_bot_iff]
      refine EReal.le_of_forall_lt_iff_le.1 fun r _ ↦ ?_
      have hdiff : B y v - B y l ≠ 0 := sub_ne_zero.2 hne_y
      let y' : E := ((r - 1) / (B y v - B y l)) • y
      have hle := concaveConjugate_le B (fun z ↦ B z l) (mem_univ y') v
      have hval : B y' v - B y' l = r - 1 := by
        simp only [y', map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [← mul_sub, div_mul_cancel₀ _ hdiff]
      rw [hval] at hle
      exact hle.trans (EReal.coe_le_coe_iff.2 (by linarith))
    exact hne hbot
  · intro heq
    have h0 : concaveConjugate B (fun y ↦ B y l) Set.univ v = 0 := by
      rw [concaveConjugate_apply]
      refine le_antisymm ?_ (le_iInf₂_iff.2 fun y _ ↦ by simp [heq y])
      exact le_trans (iInf₂_le (0 : E) (mem_univ (0 : E))) (by simp)
    rw [h0]
    exact EReal.zero_ne_bot

end ConcaveConjugate

section ConcaveConjugateGroup

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Bridge between the partial concave conjugate and the Fenchel conjugate of the convex
extension `y ↦ -h y + erealIndicator domA y`: `-concaveConjugate B h domA v =
fenchelConjugate B (fun y ↦ ((-h y : ℝ) : EReal) + erealIndicator domA y) (-v)`. -/
theorem neg_concaveConjugate_eq_fenchelConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (h : E → ℝ)
    (domA : Set E) (v : F) :
    -concaveConjugate B h domA v =
      fenchelConjugate B (fun y ↦ ((-h y : ℝ) : EReal) + erealIndicator domA y) (-v) := by
  refine le_antisymm ?_ ?_
  · rw [EReal.neg_le, concaveConjugate_apply, le_iInf₂_iff]
    intro y hy
    rw [EReal.neg_le]
    have hsub := sub_le_fenchelConjugate B
      (fun z ↦ ((-h z : ℝ) : EReal) + erealIndicator domA z) y (-v)
    refine le_trans ?_ hsub
    simp only [erealIndicator_of_mem hy, add_zero, map_neg, ← EReal.coe_neg, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    linarith
  · rw [fenchelConjugate_le_iff]
    intro y
    by_cases hy : y ∈ domA
    · have hle := concaveConjugate_le B h hy v
      rw [← EReal.neg_le_neg_iff] at hle
      refine le_trans ?_ hle
      simp only [erealIndicator_of_mem hy, add_zero, map_neg, ← EReal.coe_neg, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      linarith
    · simp [erealIndicator_of_notMem hy]

/-- **Global linear concave conjugate characterization.** When `B.flip` separates points of `F`,
the partial concave conjugate of `y ↦ B y l` on `Set.univ` avoids `⊥` if and only if `v = l`, and
equals `0` when `v = l`. -/
theorem concaveConjugate_linear_univ (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (hB : Function.Injective B.flip)
    (l v : F) :
    (concaveConjugate B (fun y ↦ B y l) Set.univ v ≠ ⊥ ↔ v = l) ∧
      concaveConjugate B (fun y ↦ B y l) Set.univ l = 0 := by
  refine ⟨?_, concaveConjugate_linear_univ_self B l⟩
  rw [concaveConjugate_linear_univ_ne_bot_iff_forall]
  refine ⟨fun heq ↦ hB (LinearMap.ext fun y ↦ ?_), fun hvl y ↦ by rw [hvl]⟩
  simpa [LinearMap.flip_apply] using heq y

end ConcaveConjugateGroup

/-! ### Ben-Tal–den Hertog–Vial concave robust reformulation theorem -/

section ConcaveRobust

private lemma iSup_coe_add_iSup_biSup {ι : Type*} (r₀ : ℝ) (S : Set ι) (f : ι → ℝ) :
    (r₀ : EReal) + ⨆ ζ ∈ S, (f ζ : EReal) = ⨆ ζ ∈ S, ((r₀ + f ζ : ℝ) : EReal) := by
  have hstep (u : ι → EReal) :
      (r₀ : EReal) + ⨆ ζ, u ζ = ⨆ ζ, ((r₀ : EReal) + u ζ) := by
    have h := (EReal.iSup_sub_coe u (-r₀)).symm
    simp only [EReal.coe_neg, sub_eq_add_neg, neg_neg] at h
    simpa only [add_comm (r₀ : EReal)] using h
  rw [hstep]
  refine iSup_congr fun ζ ↦ ?_
  by_cases hζ : ζ ∈ S
  · simp [hζ, EReal.coe_add]
  · simp [hζ]

private lemma fenchelConjugate_erealIndicator_affine {E F : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (A : F →ₗ[ℝ] E) (Z : Set F) (u₀ : E) (ψ : StrongDual ℝ E) :
    fenchelConjugate (topDualPairing ℝ E).flip (erealIndicator ((fun ζ ↦ u₀ + A ζ) '' Z)) ψ =
      (ψ u₀ : EReal) + ⨆ ζ ∈ Z, (ψ (A ζ) : EReal) := by
  rw [fenchelConjugate_apply]
  have himg : (⨆ x, ((topDualPairing ℝ E).flip x ψ : EReal) -
      erealIndicator ((fun ζ ↦ u₀ + A ζ) '' Z) x) =
      ⨆ u ∈ (fun ζ ↦ u₀ + A ζ) '' Z, (ψ u : EReal) := by
    refine le_antisymm (iSup_le fun x ↦ ?_) (iSup₂_le fun u hu ↦ ?_)
    · simp only [LinearMap.flip_apply, topDualPairing_apply]
      by_cases hx : x ∈ (fun ζ ↦ u₀ + A ζ) '' Z
      · rw [erealIndicator_of_mem hx, sub_zero]
        exact le_biSup (fun u ↦ (ψ u : EReal)) hx
      · rw [erealIndicator_of_notMem hx, EReal.sub_top]
        exact bot_le
    · refine le_iSup_of_le u ?_
      simp [LinearMap.flip_apply, topDualPairing_apply, erealIndicator_of_mem hu]
  rw [himg, iSup_coe_add_iSup_biSup]
  refine le_antisymm (iSup₂_le fun u hu ↦ ?_) (iSup₂_le fun ζ hζ ↦ ?_)
  · rcases hu with ⟨ζ, hζ, rfl⟩
    refine le_iSup₂_of_le ζ hζ ?_
    simp [map_add]
  · refine le_iSup₂_of_le (u₀ + A ζ) ⟨ζ, hζ, rfl⟩ ?_
    simp [map_add]

/-- **Ben-Tal–den Hertog–Vial concave robust reformulation theorem (finite-dimensional
normed form).** Let `E` be a finite-dimensional real normed space, `A : F →ₗ[ℝ] E`,
`Z : Set F` convex, `u₀ : E`, `U := (fun ζ ↦ u₀ + A ζ) '' Z ⊆ domA`, and `h : E → ℝ` concave on
`domA`. Under the relative-interior qualification
`(intrinsicInterior ℝ U ∩ intrinsicInterior ℝ domA).Nonempty`, the robust constraint
`∀ u ∈ U, h u ≤ r` (written as `(⨆ u ∈ U, (h u : EReal)) ≤ (r : EReal)`) holds if and only if
there exists `ψ : StrongDual ℝ E` satisfying `(ψ u₀ : EReal) + (⨆ ζ ∈ Z, (ψ (A ζ) : EReal)) -
concaveConjugate (topDualPairing ℝ E).flip h domA ψ ≤ (r : EReal)`. -/
theorem iSup_le_iff_exists_concaveConjugate_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommMonoid F] [Module ℝ F]
    (A : F →ₗ[ℝ] E) {Z : Set F} (u₀ : E) {domA : Set E} {h : E → ℝ}
    (hZ : Convex ℝ Z)
    (hU_sub : (fun ζ ↦ u₀ + A ζ) '' Z ⊆ domA)
    (hh : ConcaveOn ℝ domA h)
    (hri : (intrinsicInterior ℝ ((fun ζ ↦ u₀ + A ζ) '' Z) ∩
      intrinsicInterior ℝ domA).Nonempty)
    (r : ℝ) :
    (⨆ u ∈ (fun ζ ↦ u₀ + A ζ) '' Z, (h u : EReal)) ≤ (r : EReal) ↔
      ∃ ψ : StrongDual ℝ E,
        (ψ u₀ : EReal) + (⨆ ζ ∈ Z, (ψ (A ζ) : EReal)) -
          concaveConjugate (topDualPairing ℝ E).flip h domA ψ ≤ (r : EReal) := by
  let U : Set E := (fun ζ ↦ u₀ + A ζ) '' Z
  obtain ⟨x₀, hx₀_U_int, hx₀_dom_int⟩ := hri
  have hx₀_U : x₀ ∈ U := intrinsicInterior_subset hx₀_U_int
  have hx₀_dom : x₀ ∈ domA := intrinsicInterior_subset hx₀_dom_int
  let f : E → EReal := erealIndicator U
  let g : E → EReal := fun y ↦ ((-h y : ℝ) : EReal) + erealIndicator domA y
  have hf_bot : ∀ x, f x ≠ ⊥ := erealIndicator_ne_bot U
  have hg_bot (y : E) : g y ≠ ⊥ := by
    by_cases hy : y ∈ domA <;> simp [g, hy, erealIndicator_of_mem, erealIndicator_of_notMem]
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
    have hU_eq : U = u₀ +ᵥ (A '' Z) := by
      ext u
      simp only [U, mem_image, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      refine exists_congr fun ζ ↦ and_congr_right fun _ ↦ ?_
      exact ⟨fun h ↦ by rw [← h, neg_add_cancel_left], fun h ↦ by rw [h, add_neg_cancel_left]⟩
    have hU_conv : Convex ℝ U := hU_eq ▸ (hZ.linear_image A).vadd u₀
    exact convex_epigraph_erealIndicator_iff.2 hU_conv
  have hg_conv : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2} := by
    classical
    have hg_ite : g = fun y ↦ if y ∈ domA then ((-h y : ℝ) : EReal) else ⊤ := funext fun y ↦ by
      by_cases hy : y ∈ domA
      · simp [g, hy, erealIndicator_of_mem]
      · simp [g, hy, erealIndicator_of_notMem]
    rw [hg_ite]
    exact convexOn_iff_convex_epigraph_ite.1 hh.neg
  have hdom_f : {x : E | f x ≠ ⊤} = U := by
    ext x; simp [f]
  have hdom_g : {y : E | g y ≠ ⊤} = domA := by
    ext y; by_cases hy : y ∈ domA <;>
      simp [g, hy, erealIndicator_of_mem, erealIndicator_of_notMem]
  have hinf_eq : (⨅ x : E, (f x + g x)) = -(⨆ u ∈ U, (h u : EReal)) := by
    refine le_antisymm ?_ ?_
    · rw [EReal.le_neg, iSup₂_le_iff]
      intro u hu
      rw [EReal.le_neg, ← EReal.coe_neg]
      have hle := iInf_le (fun x ↦ f x + g x) u
      have hxd : u ∈ domA := hU_sub hu
      simpa only [f, g, hu, hxd, erealIndicator_of_mem, zero_add, add_zero] using hle
    · rw [le_iInf_iff]
      intro x
      rw [EReal.neg_le]
      by_cases hx : x ∈ U
      · have hxd : x ∈ domA := hU_sub hx
        simp only [f, g, hx, hxd, erealIndicator_of_mem, zero_add, add_zero, EReal.coe_neg,
          neg_neg]
        exact le_biSup (fun u ↦ (h u : EReal)) hx
      · have hx_top : f x + g x = ⊤ := by
          simp [f, hx, erealIndicator_of_notMem, EReal.top_add_of_ne_bot (hg_bot x)]
        rw [hx_top, EReal.neg_top]
        exact bot_le
  have hf_conj (ψ : StrongDual ℝ E) :
      fenchelConjugate (topDualPairing ℝ E).flip f ψ =
        (ψ u₀ : EReal) + ⨆ ζ ∈ Z, (ψ (A ζ) : EReal) :=
    fenchelConjugate_erealIndicator_affine A Z u₀ ψ
  have hg_conj (ψ : StrongDual ℝ E) :
      fenchelConjugate (topDualPairing ℝ E).flip g (-ψ) =
        -concaveConjugate (topDualPairing ℝ E).flip h domA ψ :=
    (neg_concaveConjugate_eq_fenchelConjugate (topDualPairing ℝ E).flip h domA ψ).symm
  have hfx₀ : f x₀ ≠ ⊤ := by simp [f, hx₀_U]
  have hgx₀ : g x₀ ≠ ⊤ := by simp [g, hx₀_dom, erealIndicator_of_mem]
  have hadj (x : E) (φ : StrongDual ℝ E) :
      (topDualPairing ℝ E).flip x ((LinearMap.id : StrongDual ℝ E →ₗ[ℝ] StrongDual ℝ E) φ) =
        (topDualPairing ℝ E).flip ((LinearMap.id : E →ₗ[ℝ] E) x) φ := rfl
  constructor
  · intro hsup
    have hsup_ne_bot : (⨆ u ∈ U, (h u : EReal)) ≠ ⊥ := fun hbot ↦ by
      have hle : ((h x₀ : ℝ) : EReal) ≤ ⨆ u ∈ U, (h u : EReal) :=
        le_biSup (fun u ↦ (h u : EReal)) hx₀_U
      rw [hbot, le_bot_iff] at hle
      exact EReal.coe_ne_bot _ hle
    have hsup_ne_top : (⨆ u ∈ U, (h u : EReal)) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hsup
    have hμ_bot : (⨅ x : E, (f x + g x)) ≠ ⊥ := by
      rw [hinf_eq, ne_eq, EReal.neg_eq_bot_iff]
      exact hsup_ne_top
    obtain ⟨_, ⟨ψ, hψf, hψg, hgap⟩, -⟩ :=
      fenchel_rockafellar_duality_intrinsicInterior hf_conv hg_conv hf_bot hg_bot
        (by simpa [hdom_f, hdom_g] using ⟨x₀, hx₀_U_int, hx₀_dom_int⟩) hμ_bot
    refine ⟨ψ, ?_⟩
    rw [← hf_conj ψ, sub_eq_add_neg, ← hg_conj ψ]
    have hf_ne_bot := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hfx₀ ψ
    have hg_ne_bot := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hgx₀ (-ψ)
    rw [hinf_eq] at hgap
    have hgap_neg : (⨆ u ∈ U, (h u : EReal)) =
        fenchelConjugate (topDualPairing ℝ E).flip f ψ +
          fenchelConjugate (topDualPairing ℝ E).flip g (-ψ) := by
      rw [← EReal.coe_toReal hsup_ne_top hsup_ne_bot, ← EReal.coe_toReal hψf hf_ne_bot,
        ← EReal.coe_toReal hψg hg_ne_bot] at hgap ⊢
      rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hgap
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      linarith
    exact hgap_neg ▸ hsup
  · rintro ⟨ψ, hdual⟩
    rw [← hf_conj ψ, sub_eq_add_neg, ← hg_conj ψ] at hdual
    have hf_ne_bot := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hfx₀ ψ
    have hg_ne_bot := fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hgx₀ (-ψ)
    have hψf : fenchelConjugate (topDualPairing ℝ E).flip f ψ ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_of_ne_bot hg_ne_bot, top_le_iff] at hdual
      exact EReal.coe_ne_top r hdual
    have hψg : fenchelConjugate (topDualPairing ℝ E).flip g (-ψ) ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.add_top_of_ne_bot hf_ne_bot, top_le_iff] at hdual
      exact EReal.coe_ne_top r hdual
    have hweak := weak_fenchel_duality_le_iInf (topDualPairing ℝ E).flip
      (topDualPairing ℝ E).flip LinearMap.id LinearMap.id hadj hf_bot hg_bot hψf hψg
    have hle_sum : (⨆ u ∈ U, (h u : EReal)) ≤
        fenchelConjugate (topDualPairing ℝ E).flip f ψ +
          fenchelConjugate (topDualPairing ℝ E).flip g (-ψ) := by
      have hneg : -(⨅ x : E, (f x + g x)) ≤
          -(-fenchelConjugate (topDualPairing ℝ E).flip f ψ -
            fenchelConjugate (topDualPairing ℝ E).flip g (-ψ)) :=
        EReal.neg_le_neg_iff.2 hweak
      rw [hinf_eq, neg_neg] at hneg
      refine hneg.trans_eq ?_
      rw [← EReal.coe_toReal hψf hf_ne_bot, ← EReal.coe_toReal hψg hg_ne_bot]
      norm_cast
      ring
    exact hle_sum.trans hdual

private lemma piDotPairing_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (v : ι → ℝ) (ζ : κ → ℝ) :
    piDotPairing ι (A *ᵥ ζ) v = piDotPairing κ ζ (Aᵀ *ᵥ v) := by
  simp only [piDotPairing_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma concaveConjugate_topDualPairing_piDotPairing {ι : Type*} [Fintype ι]
    (h : (ι → ℝ) → ℝ) (domA : Set (ι → ℝ)) (v : ι → ℝ) :
    concaveConjugate (topDualPairing ℝ (ι → ℝ)).flip h domA
        (LinearMap.toContinuousLinearMap ((piDotPairing ι).flip v)) =
      concaveConjugate (piDotPairing ι) h domA v := by
  rw [concaveConjugate_apply, concaveConjugate_apply]
  refine iInf_congr fun y ↦ iInf_congr fun _ ↦ ?_
  simp [LinearMap.flip_apply, topDualPairing_apply]

/-- **Coordinate Euclidean / matrix form of the Ben-Tal–den Hertog–Vial concave robust
reformulation theorem.** On `ι → ℝ` and `κ → ℝ` (`[Fintype ι] [Fintype κ]`, in particular
`Fin L → ℝ` and `Fin K → ℝ`) with `A : Matrix ι κ ℝ`, `u₀ : ι → ℝ`, convex `Z : Set (κ → ℝ)`,
`U := (fun ζ ↦ u₀ + A *ᵥ ζ) '' Z ⊆ domA`, concave `h` on `domA`, and
`(intrinsicInterior ℝ U ∩ intrinsicInterior ℝ domA).Nonempty`,
`(⨆ u ∈ U, (h u : EReal)) ≤ (r : EReal)` holds if and only if some `v : ι → ℝ` satisfies
`(piDotPairing ι u₀ v : EReal) + VariationalAnalysis.supportFun (piDotPairing κ) Z (Aᵀ *ᵥ v) -
concaveConjugate (piDotPairing ι) h domA v ≤ (r : EReal)`. -/
theorem pi_iSup_le_iff_exists_concaveConjugate_le
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {Z : Set (κ → ℝ)} (u₀ : ι → ℝ) {domA : Set (ι → ℝ)}
    {h : (ι → ℝ) → ℝ} (hZ : Convex ℝ Z)
    (hU_sub : (fun ζ ↦ u₀ + A *ᵥ ζ) '' Z ⊆ domA)
    (hh : ConcaveOn ℝ domA h)
    (hri : (intrinsicInterior ℝ ((fun ζ ↦ u₀ + A *ᵥ ζ) '' Z) ∩
      intrinsicInterior ℝ domA).Nonempty)
    (r : ℝ) :
    (⨆ u ∈ (fun ζ ↦ u₀ + A *ᵥ ζ) '' Z, (h u : EReal)) ≤ (r : EReal) ↔
      ∃ v : ι → ℝ,
        (piDotPairing ι u₀ v : EReal) +
          VariationalAnalysis.supportFun (piDotPairing κ) Z (Aᵀ *ᵥ v) -
          concaveConjugate (piDotPairing ι) h domA v ≤ (r : EReal) := by
  have hmain := iSup_le_iff_exists_concaveConjugate_le A.mulVecLin u₀ hZ
    (by simpa [Matrix.mulVecLin_apply] using hU_sub) hh
    (by simpa [Matrix.mulVecLin_apply] using hri) r
  simp only [Matrix.mulVecLin_apply] at hmain
  have hobj_eq (v : ι → ℝ) :
      let ψ := LinearMap.toContinuousLinearMap ((piDotPairing ι).flip v)
      (ψ u₀ : EReal) + (⨆ ζ ∈ Z, (ψ (A *ᵥ ζ) : EReal)) -
          concaveConjugate (topDualPairing ℝ (ι → ℝ)).flip h domA ψ =
        (piDotPairing ι u₀ v : EReal) +
          VariationalAnalysis.supportFun (piDotPairing κ) Z (Aᵀ *ᵥ v) -
          concaveConjugate (piDotPairing ι) h domA v := by
    intro ψ
    have hu₀ : ψ u₀ = piDotPairing ι u₀ v := by simp [ψ, LinearMap.flip_apply]
    have hsup : (⨆ ζ ∈ Z, (ψ (A *ᵥ ζ) : EReal)) =
        VariationalAnalysis.supportFun (piDotPairing κ) Z (Aᵀ *ᵥ v) := by
      rw [VariationalAnalysis.supportFun_apply]
      refine iSup_congr fun ζ ↦ iSup_congr fun _ ↦ ?_
      dsimp only [ψ]
      rw [LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply, piDotPairing_mulVec]
    rw [hu₀, hsup, concaveConjugate_topDualPairing_piDotPairing]
  rw [hmain]
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨v, rfl⟩ := exists_eq_toContinuousLinearMap_piDotPairing ψ
    exact ⟨v, (hobj_eq v).symm ▸ hψ⟩
  · rintro ⟨v, hv⟩
    exact ⟨LinearMap.toContinuousLinearMap ((piDotPairing ι).flip v), (hobj_eq v).trans_le hv⟩

end ConcaveRobust

/-! ### Sharpness counterexample -/

section Sharpness

/-- **Sharpness counterexample for relative-interior qualification.** On `E = ℝ`, `domA = Set.Ici
(0 : ℝ)`, `U = {0}` (`A = 0`, `u₀ = 0`, `Z = {0}`), and `h u = if 0 < u then 1 else 0`, all
hypotheses of `VariationalAnalysis.iSup_le_iff_exists_concaveConjugate_le` hold except
`(intrinsicInterior ℝ U ∩ intrinsicInterior ℝ domA).Nonempty` (even though
`u₀ ∈ intrinsicInterior ℝ U` and `U ⊆ domA`), yet `⨆ u ∈ U, (h u : EReal) = 0 ≤ 0` while every
`ψ : StrongDual ℝ ℝ` gives a dual value strictly above `1 / 2` (so both `r = 0` and `r = 1 / 2`
fail the robust dual inequality). -/
theorem exists_not_iSup_le_iff_without_intrinsicInterior_inter :
    let h : ℝ → ℝ := fun u ↦ if 0 < u then 1 else 0
    let domA : Set ℝ := Set.Ici 0
    let A : ℝ →ₗ[ℝ] ℝ := 0
    let u₀ : ℝ := 0
    let Z : Set ℝ := {0}
    let U : Set ℝ := (fun ζ ↦ u₀ + A ζ) '' Z
    Convex ℝ Z ∧ U ⊆ domA ∧ u₀ ∈ intrinsicInterior ℝ U ∧ ConcaveOn ℝ domA h ∧
      intrinsicInterior ℝ U ∩ intrinsicInterior ℝ domA = ∅ ∧
      (⨆ u ∈ U, (h u : EReal)) = 0 ∧
      ((⨆ u ∈ U, (h u : EReal)) ≤ ((1 / 2 : ℝ) : EReal)) ∧
      ¬ ∃ ψ : StrongDual ℝ ℝ,
        (ψ u₀ : EReal) + (⨆ ζ ∈ Z, (ψ (A ζ) : EReal)) -
          concaveConjugate (topDualPairing ℝ ℝ).flip h domA ψ ≤ ((1 / 2 : ℝ) : EReal) := by
  intro h domA A u₀ Z U
  have hU_eq : U = {0} := by
    ext u
    simp only [U, u₀, A, Z, mem_image, mem_singleton_iff, LinearMap.zero_apply, add_zero,
      exists_eq_left, eq_comm]
  have hU_sub : U ⊆ domA := by rw [hU_eq]; simp [domA]
  have hu₀_int : u₀ ∈ intrinsicInterior ℝ U := by
    rw [hU_eq, intrinsicInterior_singleton]
    exact mem_singleton 0
  have hh_conv : ConcaveOn ℝ domA h := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    simp only [h, smul_eq_mul]
    by_cases hx_pos : 0 < x <;> by_cases hy_pos : 0 < y
    · have hcomb : 0 < a * x + b * y := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy_pos
        · nlinarith [mul_nonneg hb hy]
      simp [hx_pos, hy_pos, hcomb, hab]
    · have hy0 : y = 0 := le_antisymm (not_lt.1 hy_pos) hy
      subst hy0
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, hx_pos]
      split_ifs with hax
      · linarith
      · have hax0 : a * x = 0 := le_antisymm (not_lt.1 hax) (mul_nonneg ha hx)
        rcases mul_eq_zero.1 hax0 with rfl | rfl
        · simp
        · exact absurd rfl hx_pos.ne'
    · have hx0 : x = 0 := le_antisymm (not_lt.1 hx_pos) hx
      subst hx0
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, zero_add, hy_pos]
      split_ifs with hby
      · linarith
      · have hby0 : b * y = 0 := le_antisymm (not_lt.1 hby) (mul_nonneg hb hy)
        rcases mul_eq_zero.1 hby0 with rfl | rfl
        · simp
        · exact absurd rfl hy_pos.ne'
    · have hx0 : x = 0 := le_antisymm (not_lt.1 hx_pos) hx
      have hy0 : y = 0 := le_antisymm (not_lt.1 hy_pos) hy
      subst hx0 hy0
      simp
  have h0_not_int_domA : (0 : ℝ) ∉ intrinsicInterior ℝ domA := fun hmem ↦ by
    have hdir : (1 : ℝ) ∈ (affineSpan ℝ domA).direction := by
      rw [direction_affineSpan]
      simpa using vsub_mem_vectorSpan ℝ (show (1 : ℝ) ∈ domA by norm_num [domA])
        (show (0 : ℝ) ∈ domA by norm_num [domA])
    have hev := eventually_add_smul_mem_of_mem_intrinsicInterior hmem hdir
    obtain ⟨ε, hε_mem, hε_neg⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio 0))).exists
    simp only [zero_add, smul_eq_mul, mul_one, domA, mem_Ici] at hε_mem
    have hε_lt : ε < 0 := mem_Iio.1 hε_neg
    linarith
  have hdisj_int : intrinsicInterior ℝ U ∩ intrinsicInterior ℝ domA = ∅ := by
    rw [hU_eq, intrinsicInterior_singleton]
    ext x
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    exact h0_not_int_domA
  have hsup0 : (⨆ u ∈ U, (h u : EReal)) = 0 := by
    rw [hU_eq]
    simp [h]
  refine ⟨convex_singleton 0, hU_sub, hu₀_int, hh_conv, hdisj_int, hsup0,
    by rw [hsup0, ← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num, ?_⟩
  rintro ⟨ψ, hdual⟩
  have hsupZ : (⨆ ζ ∈ Z, (ψ (A ζ) : EReal)) = 0 := by simp [Z, A]
  have hψu₀ : (ψ u₀ : EReal) = 0 := by simp [u₀]
  rw [hψu₀, hsupZ, zero_add, zero_sub] at hdual
  have hψ_eval (y : ℝ) : ψ y = y * ψ 1 := by
    conv_lhs => rw [show y = y • (1 : ℝ) by simp, map_smul, smul_eq_mul]
  have hneg_conj_gt : ((1 / 2 : ℝ) : EReal) <
      -concaveConjugate (topDualPairing ℝ ℝ).flip h domA ψ := by
    rw [EReal.lt_neg_comm]
    rcases lt_or_ge (ψ 1) 0 with hψ1 | hψ1
    · have hy_pos : 0 < (-1 : ℝ) / ψ 1 := div_pos_of_neg_of_neg (by norm_num) hψ1
      have hle := concaveConjugate_le (topDualPairing ℝ ℝ).flip h
        (show (-1 : ℝ) / ψ 1 ∈ domA by exact hy_pos.le) ψ
      simp only [LinearMap.flip_apply, topDualPairing_apply] at hle
      rw [hψ_eval ((-1 : ℝ) / ψ 1)] at hle
      have hval : (-1 : ℝ) / ψ 1 * ψ 1 = -1 := div_mul_cancel₀ _ hψ1.ne
      rw [hval] at hle
      simp only [h, hy_pos, ↓reduceIte] at hle
      exact hle.trans_lt (EReal.coe_lt_coe_iff.2 (by norm_num))
    · let y : ℝ := 1 / (4 * (ψ 1 + 1))
      have hy_pos : 0 < y := by positivity
      have hle := concaveConjugate_le (topDualPairing ℝ ℝ).flip h
        (show y ∈ domA by exact hy_pos.le) ψ
      simp only [LinearMap.flip_apply, topDualPairing_apply] at hle
      rw [hψ_eval y] at hle
      have hmul_lt : y * ψ 1 < 1 / 4 := by
        have hp : 0 < 4 * (ψ 1 + 1) := by positivity
        rw [show y * ψ 1 = ψ 1 / (4 * (ψ 1 + 1)) by ring, div_lt_div_iff₀ hp (by norm_num)]
        linarith
      simp only [h, hy_pos, ↓reduceIte] at hle
      exact hle.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  exact (hneg_conj_gt.trans_le hdual).false

end Sharpness

end VariationalAnalysis
