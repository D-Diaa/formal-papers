module

public import PaperLib.Optimization.Bilevel.Hypograph
public import Mathlib.LinearAlgebra.AffineSpace.Dimension

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coefficient Tilting on Binary-Domain Hypographs

Coefficient tilting theory on convex hulls of binary-domain hypographs: induced faces, slice
tilting quantities, tilted cuts, validity and dominance on `[0, 1]^ι × ℝ`, strict face-dimension
lifting, finite termination, facet generation, and witnesses.

## Main declarations

- **Defs & algebra**: `inducedFace`, `tiltingQty`, `tiltingQty_le_sub_of_mem`,
  `exists_attains_tiltingQty`, `tiltingQty_nonneg`, `tiltingQty_eq_zero_of_mem_inducedFace`,
  `tiltCoeff`, `tiltRhs`, `tiltCoeff_dotProduct_add`.
- **Validity, dominance & lifting**: `isUnitIntervalVec_of_mem_convexHull_binaryHypograph`,
  `tilted_isHypographCut`, `tilted_cut_tighter_of_isUnitInterval`, `inducedFace_subset_tilted`,
  `exists_mem_inducedFace_tilted_slice`, `tiltingQty_tilted_eq_zero`,
  `tilted_inducedFace_empty_of_both_pos`, `tilted_inducedFace_finrank_gt`,
  `tilted_inducedFace_ssubset`.
- **Iterated tilting & witnesses**: `inducedFace_ssubset_of_gamma_pos`,
  `finrank_vectorSpan_inducedFace_le`, `tiltingQty_eq_zero_of_finrank_eq_card`,
  `IsNontrivialTiltingStep`, `iterated_tilting_finrank_ge`, `iterated_tilting_facet`,
  `exists_terminal_tilted_cut`, `exists_strict_tilting_fin2`, `exists_zero_tilting_not_facet_fin2`.
-/

@[expose] public section

open Matrix

namespace Optimization.Bilevel

/-! ### Induced faces, tilting quantities, and tilted coefficients -/

section TiltingDefs
variable {ι : Type*}

/-- The face of `S ⊆ ℝ^ι × ℝ` induced by `α ⬝ᵥ x + γ * z ≤ β`. -/
def inducedFace [Fintype ι] (S : Set ((ι → ℝ) × ℝ)) (α : ι → ℝ) (γ β : ℝ) : Set ((ι → ℝ) × ℝ) :=
  {p ∈ S | α ⬝ᵥ p.1 + γ * p.2 = β}

lemma inducedFace_def [Fintype ι] (S : Set ((ι → ℝ) × ℝ)) (α : ι → ℝ) (γ β : ℝ) :
    inducedFace S α γ β = {p ∈ S | α ⬝ᵥ p.1 + γ * p.2 = β} := rfl

@[simp, grind =] lemma mem_inducedFace_iff [Fintype ι] {S : Set ((ι → ℝ) × ℝ)} {α : ι → ℝ}
    {γ β : ℝ} {p : (ι → ℝ) × ℝ} : p ∈ inducedFace S α γ β ↔ p ∈ S ∧ α ⬝ᵥ p.1 + γ * p.2 = β :=
  Iff.rfl

/-- The tilting quantity along `j` at `θ`: `β` minus the supremum of `α ⬝ᵥ x + γ * f x` on `θ`. -/
noncomputable def tiltingQty [Fintype ι] (D : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ)
    (α : ι → ℝ) (γ β : ℝ) (j : ι) (θ : ℝ) : ℝ :=
  β - sSup {r : ℝ | ∃ x ∈ D, x j = θ ∧ α ⬝ᵥ x + γ * f x = r}

lemma tiltingQty_def [Fintype ι] (D : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) (α : ι → ℝ) (γ β : ℝ) (j : ι)
    (θ : ℝ) : tiltingQty D f α γ β j θ =
      β - sSup {r : ℝ | ∃ x ∈ D, x j = θ ∧ α ⬝ᵥ x + γ * f x = r} := rfl

@[simp, grind =] lemma tiltingQty_apply [Fintype ι] (D : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ)
    (α : ι → ℝ) (γ β : ℝ) (j : ι) (θ : ℝ) : tiltingQty D f α γ β j θ =
      β - sSup {r : ℝ | ∃ x ∈ D, x j = θ ∧ α ⬝ᵥ x + γ * f x = r} := rfl

private lemma sliceValues_finite [Fintype ι] {D : Set (ι → ℝ)} (hD : ∀ x ∈ D, IsBinaryVec x)
    (f : (ι → ℝ) → ℝ) (α : ι → ℝ) (γ : ℝ) (j : ι) (θ : ℝ) :
    {r : ℝ | ∃ x ∈ D, x j = θ ∧ α ⬝ᵥ x + γ * f x = r}.Finite := by
  have hS : {x ∈ D | x j = θ}.Finite := (finite_isBinaryVec (ι := ι)).subset fun x hx ↦ hD x hx.1
  exact (hS.image (fun x ↦ α ⬝ᵥ x + γ * f x)).subset fun _ ⟨x, hxD, hxj, hr⟩ ↦ ⟨x, ⟨hxD, hxj⟩, hr⟩

/-- Every `x ∈ D` with `x j = θ` has slack at least `tiltingQty D f α γ β j θ`. -/
theorem tiltingQty_le_sub_of_mem [Fintype ι] {D : Set (ι → ℝ)} (hD : ∀ x ∈ D, IsBinaryVec x)
    (f : (ι → ℝ) → ℝ) (α : ι → ℝ) (γ β : ℝ) {j : ι} {θ : ℝ} {x : ι → ℝ} (hx : x ∈ D)
    (hxj : x j = θ) : tiltingQty D f α γ β j θ ≤ β - (α ⬝ᵥ x + γ * f x) := by
  rw [tiltingQty_def]
  linarith [le_csSup (sliceValues_finite hD f α γ j θ).bddAbove ⟨x, hx, hxj, rfl⟩]

/-- On any nonempty binary slice `{x ∈ D | x j = θ}`, some `x ∈ D` attains `tiltingQty`. -/
theorem exists_attains_tiltingQty [Fintype ι] {D : Set (ι → ℝ)} (hD : ∀ x ∈ D, IsBinaryVec x)
    (f : (ι → ℝ) → ℝ) (α : ι → ℝ) (γ β : ℝ) {j : ι} {θ : ℝ} (hne : ({x ∈ D | x j = θ}).Nonempty) :
    ∃ x ∈ D, x j = θ ∧ α ⬝ᵥ x + γ * f x = β - tiltingQty D f α γ β j θ := by
  have hSfin : {x ∈ D | x j = θ}.Finite := (finite_isBinaryVec (ι := ι)).subset fun x hx ↦ hD x hx.1
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x, hxS, hmax⟩ := Finset.exists_max_image hSfin.toFinset (fun u ↦ α ⬝ᵥ u + γ * f u)
    ⟨x₀, hSfin.mem_toFinset.mpr hx₀⟩
  obtain ⟨hxD, hxj⟩ := hSfin.mem_toFinset.mp hxS
  have hsup : sSup {r : ℝ | ∃ u ∈ D, u j = θ ∧ α ⬝ᵥ u + γ * f u = r} = α ⬝ᵥ x + γ * f x :=
    le_antisymm (csSup_le ⟨_, x, hxD, hxj, rfl⟩ fun _ ⟨u, huD, huj, hEq⟩ ↦
      hEq ▸ hmax u (hSfin.mem_toFinset.mpr ⟨huD, huj⟩))
      (le_csSup (sliceValues_finite hD f α γ j θ).bddAbove ⟨x, hxD, hxj, rfl⟩)
  exact ⟨x, hxD, hxj, by rw [tiltingQty_def, hsup]; ring⟩

/-- For a valid cut on a binary-domain hypograph, `tiltingQty` is nonnegative on nonempty slices. -/
theorem tiltingQty_nonneg [Fintype ι] {D : Set (ι → ℝ)} (hD : ∀ x ∈ D, IsBinaryVec x)
    (f : (ι → ℝ) → ℝ) {α : ι → ℝ} {γ β : ℝ} {j : ι} {θ : ℝ} (hne : ({x ∈ D | x j = θ}).Nonempty)
    (hcut : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β) :
    0 ≤ tiltingQty D f α γ β j θ := by
  obtain ⟨x, hxD, _, hval⟩ := exists_attains_tiltingQty hD f α γ β hne
  linarith [hcut (x, f x) (subset_convexHull ℝ _ ⟨hxD, le_rfl⟩)]

/-- If `(x, f x)` on `x j = θ` lies in the induced face of a valid cut, `tiltingQty` vanishes. -/
theorem tiltingQty_eq_zero_of_mem_inducedFace [Fintype ι] {D : Set (ι → ℝ)}
    (hD : ∀ x ∈ D, IsBinaryVec x) (f : (ι → ℝ) → ℝ) {α : ι → ℝ} {γ β : ℝ} {j : ι} {θ : ℝ}
    {x : ι → ℝ} (hx : x ∈ D) (hxj : x j = θ)
    (hcut : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β)
    (hface : (x, f x) ∈ inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
      α γ β) : tiltingQty D f α γ β j θ = 0 :=
  le_antisymm (by linarith [tiltingQty_le_sub_of_mem hD f α γ β hx hxj, hface.2])
    (tiltingQty_nonneg hD f ⟨x, hx, hxj⟩ hcut)

/-- The tilted coefficient vector updating coordinate `j` of `α` to `α j + t₁ - t₀`. -/
def tiltCoeff [DecidableEq ι] (α : ι → ℝ) (j : ι) (t₀ t₁ : ℝ) : ι → ℝ :=
  Function.update α j (α j + t₁ - t₀)

lemma tiltCoeff_def [DecidableEq ι] (α : ι → ℝ) (j : ι) (t₀ t₁ : ℝ) :
    tiltCoeff α j t₀ t₁ = Function.update α j (α j + t₁ - t₀) := rfl

@[simp, grind =] lemma tiltCoeff_self [DecidableEq ι] (α : ι → ℝ) (j : ι) (t₀ t₁ : ℝ) :
    tiltCoeff α j t₀ t₁ j = α j + t₁ - t₀ := by simp [tiltCoeff_def]

@[simp, grind =] lemma tiltCoeff_of_ne [DecidableEq ι] (α : ι → ℝ) {i j : ι} (h : i ≠ j)
    (t₀ t₁ : ℝ) : tiltCoeff α j t₀ t₁ i = α i := by simp [tiltCoeff_def, h]

/-- The tilted right-hand side obtained from `β` by subtracting `t₀`. -/
def tiltRhs (β t₀ : ℝ) : ℝ := β - t₀

lemma tiltRhs_def (β t₀ : ℝ) : tiltRhs β t₀ = β - t₀ := rfl

@[simp, grind =] lemma tiltRhs_apply (β t₀ : ℝ) : tiltRhs β t₀ = β - t₀ := rfl

/-- Algebraic slack identity relating the tilted and original linear expressions. -/
theorem tiltCoeff_dotProduct_add [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (j : ι) (t₀ t₁ γ β : ℝ) (x : ι → ℝ) (z : ℝ) :
    tiltCoeff α j t₀ t₁ ⬝ᵥ x + γ * z - tiltRhs β t₀ =
      (α ⬝ᵥ x + γ * z - β) + (t₀ * (1 - x j) + t₁ * x j) := by
  have hdot : tiltCoeff α j t₀ t₁ ⬝ᵥ x = α ⬝ᵥ x + (t₁ - t₀) * x j := by
    simp only [dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i ↦ α i * x i) (Finset.mem_univ j),
      Finset.sum_congr rfl fun i hi ↦ by rw [tiltCoeff_of_ne α (Finset.ne_of_mem_erase hi)],
      tiltCoeff_self]; ring
  rw [hdot, tiltRhs_def]; ring
end TiltingDefs

/-! ### Validity, dominance, and face-dimension lifting -/

section TiltingTheory
variable {ι : Type*}

/-- Every point in the convex hull of a binary-domain hypograph lies in `[0, 1]^ι × ℝ`. -/
theorem isUnitIntervalVec_of_mem_convexHull_binaryHypograph {D : Set (ι → ℝ)}
    {φ : (ι → ℝ) → EReal} (hD : ∀ x ∈ D, IsBinaryVec x) {p : (ι → ℝ) × ℝ}
    (hp : p ∈ convexHull ℝ (binaryHypograph D φ)) : IsUnitIntervalVec p.1 := by
  have hsub : binaryHypograph D φ ⊆ {q : (ι → ℝ) × ℝ | IsUnitIntervalVec q.1} :=
    fun q hq ↦ (hD q.1 hq.1).isUnitIntervalVec
  refine convexHull_min hsub (fun q₁ hq₁ q₂ hq₂ a b ha hb hab i ↦ ?_) hp
  simp only [Set.mem_ofPred_eq, isUnitIntervalVec_iff] at hq₁ hq₂ ⊢
  simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [(hq₁ i).1, (hq₂ i).1], by nlinarith [(hq₁ i).2, (hq₂ i).2]⟩

/-- Dominance of the tilted inequality over the original inequality on `[0, 1]^ι × ℝ`. -/
theorem tilted_cut_tighter_of_isUnitInterval [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} {γ β : ℝ} {j : ι} {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁)
    {p : (ι → ℝ) × ℝ} (hp : IsUnitIntervalVec p.1)
    (htilted : tiltCoeff α j t₀ t₁ ⬝ᵥ p.1 + γ * p.2 ≤ tiltRhs β t₀) : α ⬝ᵥ p.1 + γ * p.2 ≤ β := by
  have hid := tiltCoeff_dotProduct_add α j t₀ t₁ γ β p.1 p.2; nlinarith [(hp j).1, (hp j).2]

/-- Validity of the tilted inequality on the convex hull of a binary-domain hypograph. -/
theorem tilted_isHypographCut [Fintype ι] [DecidableEq ι] {D : Set (ι → ℝ)}
    (hD : ∀ x ∈ D, IsBinaryVec x) (f : (ι → ℝ) → ℝ) {α : ι → ℝ} {γ β : ℝ} {j : ι}
    (hcut : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β) :
    IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
      (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
      (tiltRhs β (tiltingQty D f α γ β j 0)) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀D⟩
  · intro p hp
    have he : binaryHypograph (∅ : Set (ι → ℝ)) (fun u ↦ (f u : EReal)) = ∅ := by ext; simp
    rw [he, convexHull_empty] at hp; exact hp.elim
  · have hγ := isHypographCut_gamma_nonneg ⟨(x₀, f x₀), hx₀D, le_rfl⟩ hcut
    rw [isHypographCut_convexHull_iff, isHypographCut_binaryHypograph_iff_binaryGraph hγ]
    rintro ⟨x, z⟩ ⟨hxD, hz⟩; obtain rfl : z = f x := EReal.coe_eq_coe_iff.mp hz
    have hid := tiltCoeff_dotProduct_add α j
      (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1) γ β x (f x)
    rcases hD x hxD j with hj | hj <;>
      (rw [hj] at hid; linarith [tiltingQty_le_sub_of_mem hD f α γ β hxD hj])

/-- The tilted inequality is tight at a graph point on both slices `x j = 0` and `x j = 1`. -/
theorem exists_mem_inducedFace_tilted_slice [Fintype ι] [DecidableEq ι] {D : Set (ι → ℝ)}
    (hD : ∀ x ∈ D, IsBinaryVec x) (f : (ι → ℝ) → ℝ) (α : ι → ℝ) (γ β : ℝ) {j : ι}
    (h0 : ({x ∈ D | x j = 0}).Nonempty) (h1 : ({x ∈ D | x j = 1}).Nonempty) :
    (∃ x ∈ D, x j = 0 ∧ (x, f x) ∈ inducedFace (convexHull ℝ
      (binaryHypograph D (fun u ↦ (f u : EReal))))
      (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
      (tiltRhs β (tiltingQty D f α γ β j 0))) ∧
    (∃ x ∈ D, x j = 1 ∧ (x, f x) ∈ inducedFace (convexHull ℝ
      (binaryHypograph D (fun u ↦ (f u : EReal))))
      (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
      (tiltRhs β (tiltingQty D f α γ β j 0))) := by
  have hslice : ∀ {θ : ℝ}, θ = 0 ∨ θ = 1 → ({x ∈ D | x j = θ}).Nonempty →
      ∃ x ∈ D, x j = θ ∧ (x, f x) ∈ inducedFace (convexHull ℝ
        (binaryHypograph D (fun u ↦ (f u : EReal))))
        (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
        (tiltRhs β (tiltingQty D f α γ β j 0)) := fun hθ hne ↦ by
    obtain ⟨x, hxD, hxj, hval⟩ := exists_attains_tiltingQty hD f α γ β hne
    have hid := tiltCoeff_dotProduct_add α j
      (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1) γ β x (f x)
    rcases hθ with rfl | rfl <;>
      (rw [hxj] at hid; exact ⟨x, hxD, hxj, subset_convexHull ℝ _ ⟨hxD, le_rfl⟩, by linarith⟩)
  exact ⟨hslice (Or.inl rfl) h0, hslice (Or.inr rfl) h1⟩

private lemma tilting_slack_eq_zero_of_mem_inducedFace [Fintype ι] {D : Set (ι → ℝ)}
    (hD : ∀ x ∈ D, IsBinaryVec x) (f : (ι → ℝ) → ℝ) {α : ι → ℝ} {γ β : ℝ} {j : ι}
    (h0 : ({x ∈ D | x j = 0}).Nonempty) (h1 : ({x ∈ D | x j = 1}).Nonempty)
    (hcut : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β)
    {p : (ι → ℝ) × ℝ}
    (hp : p ∈ inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β) :
    tiltingQty D f α γ β j 0 * (1 - p.1 j) + tiltingQty D f α γ β j 1 * p.1 j = 0 := by
  classical
  have hu := isUnitIntervalVec_of_mem_convexHull_binaryHypograph hD hp.1
  have ht₀ := tiltingQty_nonneg hD f h0 hcut; have ht₁ := tiltingQty_nonneg hD f h1 hcut
  have htilted := tilted_isHypographCut hD f (j := j) hcut p hp.1
  have hid := tiltCoeff_dotProduct_add α j
    (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1) γ β p.1 p.2
  nlinarith [hp.2, (hu j).1, (hu j).2]

private lemma one_le_finrank_vectorSpan_of_ne [Finite ι] {S : Set ((ι → ℝ) × ℝ)}
    {p q : (ι → ℝ) × ℝ} (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    1 ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
  have hlt : Module.finrank ℝ (⊥ : Submodule ℝ ((ι → ℝ) × ℝ)) <
      Module.finrank ℝ (vectorSpan ℝ S) := Submodule.finrank_lt_finrank_of_lt <| by
    rw [bot_lt_iff_ne_bot, ne_eq, vectorSpan_eq_bot_iff_subsingleton]
    exact fun hsub ↦ hne (hsub hp hq)
  rw [finrank_bot] at hlt; exact Nat.succ_le_of_lt hlt

private lemma vectorSpan_lt_of_const_coord {F F' : Set ((ι → ℝ) × ℝ)} (j : ι) (θ : ℝ)
    (hsub : F ⊆ F') (hconst : ∀ p ∈ F, p.1 j = θ) {p q : (ι → ℝ) × ℝ} (hpF : p ∈ F)
    (hqF' : q ∈ F') (hne : q.1 j ≠ θ) : vectorSpan ℝ F < vectorSpan ℝ F' := by
  refine lt_of_le_of_ne (vectorSpan_mono ℝ hsub) fun heq ↦ hne ?_
  have hker : vectorSpan ℝ F ≤
      LinearMap.ker ((LinearMap.proj j).comp (LinearMap.fst ℝ (ι → ℝ) ℝ)) := by
    rw [vectorSpan_def, Submodule.span_le]; rintro v ⟨a, ha, b, hb, rfl⟩
    simp [vsub_eq_sub, hconst a ha, hconst b hb]
  have hzero := hker (heq.symm ▸ vsub_mem_vectorSpan ℝ hqF' (hsub hpF))
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.proj_apply,
    vsub_eq_sub, Prod.fst_sub, Pi.sub_apply] at hzero; linarith [hconst p hpF]

section BothSlices
variable [Fintype ι] [DecidableEq ι] {D : Set (ι → ℝ)} (hD : ∀ x ∈ D, IsBinaryVec x)
  (f : (ι → ℝ) → ℝ) {α : ι → ℝ} {γ β : ℝ} {j : ι} (h0 : ({x ∈ D | x j = 0}).Nonempty)
  (h1 : ({x ∈ D | x j = 1}).Nonempty)
  (hcut : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β)
include hD h0 h1 hcut

/-- Tilting preserves every point of the original induced face. -/
theorem inducedFace_subset_tilted :
    inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β ⊆
      inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
        (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
        (tiltRhs β (tiltingQty D f α γ β j 0)) := fun p hp ↦ by
  have hs := tilting_slack_eq_zero_of_mem_inducedFace hD f h0 h1 hcut hp
  have hid := tiltCoeff_dotProduct_add α j
    (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1) γ β p.1 p.2
  exact ⟨hp.1, by linarith [hp.2]⟩

/-- After tilting along coordinate `j`, both slice tilting quantities along `j` vanish. -/
theorem tiltingQty_tilted_eq_zero :
    tiltingQty D f (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
        (tiltRhs β (tiltingQty D f α γ β j 0)) j 0 = 0 ∧
      tiltingQty D f (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
        (tiltRhs β (tiltingQty D f α γ β j 0)) j 1 = 0 := by
  have hcut' := tilted_isHypographCut hD f (j := j) hcut
  obtain ⟨⟨_, hx₀D, hx₀j, hf₀⟩, ⟨_, hx₁D, hx₁j, hf₁⟩⟩ :=
    exists_mem_inducedFace_tilted_slice hD f α γ β h0 h1
  exact ⟨tiltingQty_eq_zero_of_mem_inducedFace hD f hx₀D hx₀j hcut' hf₀,
    tiltingQty_eq_zero_of_mem_inducedFace hD f hx₁D hx₁j hcut' hf₁⟩

/-- If both tilting quantities along `j` are positive, the original face is empty and the tilted
face has direction-space dimension at least `1`. -/
theorem tilted_inducedFace_empty_of_both_pos
    (ht₀ : 0 < tiltingQty D f α γ β j 0) (ht₁ : 0 < tiltingQty D f α γ β j 1) :
    inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β = ∅ ∧
      1 ≤ Module.finrank ℝ (vectorSpan ℝ (inducedFace (convexHull ℝ
        (binaryHypograph D (fun u ↦ (f u : EReal))))
        (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
        (tiltRhs β (tiltingQty D f α γ β j 0)))) := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_, ?_⟩
  · have hu := isUnitIntervalVec_of_mem_convexHull_binaryHypograph hD hp.1
    have hs := tilting_slack_eq_zero_of_mem_inducedFace hD f h0 h1 hcut hp
    nlinarith [lt_min ht₀ ht₁, min_le_left (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1),
      min_le_right (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1), (hu j).1, (hu j).2]
  · obtain ⟨⟨_, _, hx₀j, hf₀⟩, ⟨_, _, hx₁j, hf₁⟩⟩ :=
      exists_mem_inducedFace_tilted_slice hD f α γ β h0 h1
    exact one_le_finrank_vectorSpan_of_ne hf₁ hf₀ fun hEq ↦ by
      linarith [congrFun (congrArg Prod.fst hEq) j]

private lemma tilted_inducedFace_vectorSpan_lt
    (hpos : 0 < tiltingQty D f α γ β j 0 ∨ 0 < tiltingQty D f α γ β j 1) :
    vectorSpan ℝ (inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β) <
      vectorSpan ℝ (inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
        (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
        (tiltRhs β (tiltingQty D f α γ β j 0))) := by
  set H := convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))
  set t₀ := tiltingQty D f α γ β j 0; set t₁ := tiltingQty D f α γ β j 1
  set F := inducedFace H α γ β; set F' := inducedFace H (tiltCoeff α j t₀ t₁) γ (tiltRhs β t₀)
  have hsub : F ⊆ F' := inducedFace_subset_tilted hD f h0 h1 hcut
  obtain ⟨⟨_, _, hx₀j, hf₀⟩, ⟨_, _, hx₁j, hf₁⟩⟩ :=
    exists_mem_inducedFace_tilted_slice hD f α γ β h0 h1
  by_cases hboth : 0 < t₀ ∧ 0 < t₁
  · obtain ⟨hempty, hfin⟩ := tilted_inducedFace_empty_of_both_pos hD f h0 h1 hcut hboth.1 hboth.2
    change F = ∅ at hempty; change 1 ≤ Module.finrank ℝ (vectorSpan ℝ F') at hfin
    rw [hempty, vectorSpan_empty, bot_lt_iff_ne_bot]; intro hb; rw [hb, finrank_bot] at hfin; omega
  · have hbranch : ∀ (θ θ' : ℝ) {q : (ι → ℝ) × ℝ}, θ ≠ θ' → q ∈ F' → q.1 j = θ' →
        ({x ∈ D | x j = θ}).Nonempty → tiltingQty D f α γ β j θ = 0 →
        (∀ p ∈ F, p.1 j = θ) → vectorSpan ℝ F < vectorSpan ℝ F' :=
        fun θ θ' q hne hq hqj hneθ htθ hc ↦ by
      obtain ⟨y, hyD, _, hyval⟩ := exists_attains_tiltingQty hD f α γ β hneθ
      have hyF : (y, f y) ∈ F :=
        ⟨subset_convexHull ℝ _ ⟨hyD, le_rfl⟩, by linarith⟩
      exact vectorSpan_lt_of_const_coord j θ hsub hc hyF hq (by rw [hqj]; exact hne.symm)
    rcases hpos with ht₀_pos | ht₁_pos
    · have ht₁0 : t₁ = 0 :=
        le_antisymm (not_lt.mp fun h ↦ hboth ⟨ht₀_pos, h⟩) (tiltingQty_nonneg hD f h1 hcut)
      refine hbranch 1 0 one_ne_zero hf₀ hx₀j h1 ht₁0 fun p hp ↦ ?_
      have hs := tilting_slack_eq_zero_of_mem_inducedFace hD f h0 h1 hcut hp
      change t₀ * (1 - p.1 j) + t₁ * p.1 j = 0 at hs; rw [ht₁0, zero_mul, add_zero] at hs
      linarith [(mul_eq_zero.mp hs).resolve_left ht₀_pos.ne']
    · have ht₀0 : t₀ = 0 :=
        le_antisymm (not_lt.mp fun h ↦ hboth ⟨h, ht₁_pos⟩) (tiltingQty_nonneg hD f h0 hcut)
      refine hbranch 0 1 zero_ne_one hf₁ hx₁j h0 ht₀0 fun p hp ↦ ?_
      have hs := tilting_slack_eq_zero_of_mem_inducedFace hD f h0 h1 hcut hp
      change t₀ * (1 - p.1 j) + t₁ * p.1 j = 0 at hs; rw [ht₀0, zero_mul, zero_add] at hs
      exact (mul_eq_zero.mp hs).resolve_left ht₁_pos.ne'

/-- Whenever a tilting quantity along `j` is positive, `finrank (vectorSpan ℝ F)` strictly rises. -/
theorem tilted_inducedFace_finrank_gt
    (hpos : 0 < tiltingQty D f α γ β j 0 ∨ 0 < tiltingQty D f α γ β j 1) :
    Module.finrank ℝ (vectorSpan ℝ
      (inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β)) <
      Module.finrank ℝ (vectorSpan ℝ (inducedFace (convexHull ℝ
        (binaryHypograph D (fun u ↦ (f u : EReal))))
        (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
        (tiltRhs β (tiltingQty D f α γ β j 0)))) :=
  Submodule.finrank_lt_finrank_of_lt (tilted_inducedFace_vectorSpan_lt hD f h0 h1 hcut hpos)

/-- Whenever a tilting quantity along `j` is positive, the tilted face strictly contains `F` and
contains a point outside `affineSpan ℝ F`. -/
theorem tilted_inducedFace_ssubset
    (hpos : 0 < tiltingQty D f α γ β j 0 ∨ 0 < tiltingQty D f α γ β j 1) :
    inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β ⊂
      inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
        (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
        (tiltRhs β (tiltingQty D f α γ β j 0)) ∧
      ∃ p ∈ inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
        (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
        (tiltRhs β (tiltingQty D f α γ β j 0)), p ∉ affineSpan ℝ
          (inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β) := by
  have hlt := tilted_inducedFace_vectorSpan_lt hD f h0 h1 hcut hpos
  have hex : ∃ p ∈ inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
      (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
      (tiltRhs β (tiltingQty D f α γ β j 0)), p ∉ affineSpan ℝ (inducedFace
      (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β) := by
    by_contra hall; push Not at hall
    have hdir := AffineSubspace.direction_le (affineSpan_le.mpr hall)
    simp only [direction_affineSpan] at hdir; exact (not_le_of_gt hlt) hdir
  obtain ⟨p, hpF', hpnot⟩ := hex
  exact ⟨Set.ssubset_iff_exists.mpr ⟨inducedFace_subset_tilted hD f h0 h1 hcut, p, hpF',
    fun hpF ↦ hpnot (subset_affineSpan ℝ _ hpF)⟩, p, hpF', hpnot⟩
end BothSlices
end TiltingTheory

/-! ### Proper-face bounds, iterated tilting termination, and facet generation -/

section IteratedTilting
variable {ι : Type*}

/-- Every valid cut with `γ > 0` induces a proper face of a nonempty hypograph convex hull. -/
theorem inducedFace_ssubset_of_gamma_pos [Fintype ι] {D : Set (ι → ℝ)} (hDne : D.Nonempty)
    (f : (ι → ℝ) → ℝ) {α : ι → ℝ} {γ β : ℝ} (hγ : 0 < γ)
    (hcut : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β) :
    inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β ⊂
      convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))) := by
  obtain ⟨x, hxD⟩ := hDne
  have hxH : (x, f x) ∈ convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))) :=
    subset_convexHull ℝ _ ⟨hxD, le_rfl⟩
  exact Set.ssubset_iff_exists.mpr ⟨fun _ hp ↦ hp.1, (x, f x - 1),
    mem_convexHull_binaryHypograph_of_le hxH (by linarith),
    fun hmem ↦ by linarith [hcut (x, f x) hxH, hmem.2]⟩

/-- Any face induced by a linear equation with `γ ≠ 0` has `finrank (vectorSpan ℝ F) ≤ card ι`. -/
theorem finrank_vectorSpan_inducedFace_le [Fintype ι] (S : Set ((ι → ℝ) × ℝ)) (α : ι → ℝ) {γ : ℝ}
    (hγ : γ ≠ 0) (β : ℝ) : Module.finrank ℝ (vectorSpan ℝ (inducedFace S α γ β)) ≤
      Fintype.card ι := by
  let ψ : ((ι → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ α ⬝ᵥ p.1 + γ * p.2
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  have hle : vectorSpan ℝ (inducedFace S α γ β) ≤ LinearMap.ker ψ := by
    rw [vectorSpan_def, Submodule.span_le]; rintro v ⟨p, hp, q, hq, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ψ, LinearMap.coe_mk, AddHom.coe_mk,
      vsub_eq_sub, Prod.fst_sub, Prod.snd_sub, dotProduct_sub]; linarith [hp.2, hq.2]
  have hsurj : LinearMap.range ψ = ⊤ :=
    Submodule.eq_top_iff'.mpr fun r ↦ ⟨(0, r / γ), by simp [ψ, mul_div_cancel₀ r hγ]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_pi, Module.finrank_self] at hrank
  exact (Submodule.finrank_mono hle).trans (by omega)

/-- Necessity of vanishing tilting quantities at maximal dimension `Fintype.card ι`. -/
theorem tiltingQty_eq_zero_of_finrank_eq_card [Fintype ι] {D : Set (ι → ℝ)}
    (hD : ∀ x ∈ D, IsBinaryVec x) (f : (ι → ℝ) → ℝ) {α : ι → ℝ} {γ β : ℝ} (hγ : γ ≠ 0) {j : ι}
    (h0 : ({x ∈ D | x j = 0}).Nonempty) (h1 : ({x ∈ D | x j = 1}).Nonempty)
    (hcut : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (inducedFace (convexHull ℝ
      (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β)) = Fintype.card ι) :
    tiltingQty D f α γ β j 0 = 0 ∧ tiltingQty D f α γ β j 1 = 0 := by
  classical
  have ht₀ := tiltingQty_nonneg hD f h0 hcut; have ht₁ := tiltingQty_nonneg hD f h1 hcut
  by_contra hne
  have hpos : 0 < tiltingQty D f α γ β j 0 ∨ 0 < tiltingQty D f α γ β j 1 := by
    by_contra hnot; push Not at hnot; exact hne ⟨le_antisymm hnot.1 ht₀, le_antisymm hnot.2 ht₁⟩
  have hlt := (tilted_inducedFace_finrank_gt hD f h0 h1 hcut hpos).trans_le
    (finrank_vectorSpan_inducedFace_le _ _ hγ _); omega

/-- A single nontrivial tilting step from `(α, β)` to `(α', β')` along coordinate `j`. -/
def IsNontrivialTiltingStep [Fintype ι] [DecidableEq ι] (D : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ)
    (γ : ℝ) (α : ι → ℝ) (β : ℝ) (α' : ι → ℝ) (β' : ℝ) (j : ι) : Prop :=
  ({x ∈ D | x j = 0}).Nonempty ∧ ({x ∈ D | x j = 1}).Nonempty ∧
  (0 < tiltingQty D f α γ β j 0 ∨ 0 < tiltingQty D f α γ β j 1) ∧
  α' = tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1) ∧
  β' = tiltRhs β (tiltingQty D f α γ β j 0)

lemma isNontrivialTiltingStep_def [Fintype ι] [DecidableEq ι] (D : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ)
    (γ : ℝ) (α : ι → ℝ) (β : ℝ) (α' : ι → ℝ) (β' : ℝ) (j : ι) :
    IsNontrivialTiltingStep D f γ α β α' β' j = (({x ∈ D | x j = 0}).Nonempty ∧
      ({x ∈ D | x j = 1}).Nonempty ∧ (0 < tiltingQty D f α γ β j 0 ∨ 0 < tiltingQty D f α γ β j 1) ∧
      α' = tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1) ∧
      β' = tiltRhs β (tiltingQty D f α γ β j 0)) := rfl

@[simp, grind =] lemma isNontrivialTiltingStep_iff [Fintype ι] [DecidableEq ι] {D : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} {γ : ℝ} {α : ι → ℝ} {β : ℝ} {α' : ι → ℝ} {β' : ℝ} {j : ι} :
    IsNontrivialTiltingStep D f γ α β α' β' j ↔ ({x ∈ D | x j = 0}).Nonempty ∧
      ({x ∈ D | x j = 1}).Nonempty ∧ (0 < tiltingQty D f α γ β j 0 ∨ 0 < tiltingQty D f α γ β j 1) ∧
      α' = tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1) ∧
      β' = tiltRhs β (tiltingQty D f α γ β j 0) := Iff.rfl

section Sequence
variable [Fintype ι] [DecidableEq ι] {D : Set (ι → ℝ)} (hD : ∀ x ∈ D, IsBinaryVec x)
  (f : (ι → ℝ) → ℝ) {γ : ℝ} {m : ℕ} {α : Fin (m + 1) → ι → ℝ} {β : Fin (m + 1) → ℝ} {j : Fin m → ι}
  (hcut₀ : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
    (α 0) γ (β 0))
  (hstep : ∀ s : Fin m, IsNontrivialTiltingStep D f γ
    (α s.castSucc) (β s.castSucc) (α s.succ) (β s.succ) (j s))
include hD hcut₀ hstep

/-- Every iterate `s` in a nontrivial tilting sequence remains valid and lifts
`finrank (vectorSpan ℝ F)` by at least `s.val`. -/
theorem iterated_tilting_finrank_ge : ∀ s : Fin (m + 1),
    IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) (α s) γ (β s) ∧
      Module.finrank ℝ (vectorSpan ℝ (inducedFace (convexHull ℝ
        (binaryHypograph D (fun u ↦ (f u : EReal)))) (α 0) γ (β 0))) + s.val ≤
        Module.finrank ℝ (vectorSpan ℝ (inducedFace (convexHull ℝ
          (binaryHypograph D (fun u ↦ (f u : EReal)))) (α s) γ (β s))) := fun s ↦
  Fin.inductionOn s ⟨hcut₀, by simp⟩ fun k ⟨ihcut, ihdim⟩ ↦ by
    obtain ⟨h0, h1, hpos, hα, hβ⟩ := hstep k
    have hlt := tilted_inducedFace_finrank_gt hD f h0 h1 ihcut hpos; rw [← hα, ← hβ] at hlt
    refine ⟨by rw [hα, hβ]; exact tilted_isHypographCut hD f ihcut, ?_⟩
    simp only [Fin.val_castSucc] at ihdim; simp only [Fin.val_succ]; omega

/-- Facet generation by iterated tilting: when `0 < γ`, `D` is nonempty, and
`finrank (vectorSpan ℝ F₀) + m = Fintype.card ι`, the terminal cut is valid, induces a proper face
of dimension `Fintype.card ι`, and has all slice tilting quantities equal to zero. -/
theorem iterated_tilting_facet (hDne : D.Nonempty) (hγ : 0 < γ)
    (hmax : Module.finrank ℝ (vectorSpan ℝ (inducedFace (convexHull ℝ
      (binaryHypograph D (fun u ↦ (f u : EReal)))) (α 0) γ (β 0))) + m = Fintype.card ι) :
    IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
        (α (Fin.last m)) γ (β (Fin.last m)) ∧
      inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
        (α (Fin.last m)) γ (β (Fin.last m)) ⊂
        convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))) ∧
      Module.finrank ℝ (vectorSpan ℝ (inducedFace (convexHull ℝ
        (binaryHypograph D (fun u ↦ (f u : EReal)))) (α (Fin.last m)) γ (β (Fin.last m)))) =
        Fintype.card ι ∧
      ∀ k : ι, ({x ∈ D | x k = 0}).Nonempty → ({x ∈ D | x k = 1}).Nonempty →
        tiltingQty D f (α (Fin.last m)) γ (β (Fin.last m)) k 0 = 0 ∧
        tiltingQty D f (α (Fin.last m)) γ (β (Fin.last m)) k 1 = 0 := by
  obtain ⟨hcutm, hge⟩ := iterated_tilting_finrank_ge hD f hcut₀ hstep (Fin.last m)
  simp only [Fin.val_last] at hge
  have hdim : Module.finrank ℝ (vectorSpan ℝ (inducedFace (convexHull ℝ
      (binaryHypograph D (fun u ↦ (f u : EReal)))) (α (Fin.last m)) γ (β (Fin.last m)))) =
      Fintype.card ι := le_antisymm (finrank_vectorSpan_inducedFace_le _ _ hγ.ne' _) (by omega)
  exact ⟨hcutm, inducedFace_ssubset_of_gamma_pos hDne f hγ hcutm, hdim,
    fun k h0 h1 ↦ tiltingQty_eq_zero_of_finrank_eq_card hD f hγ.ne' h0 h1 hcutm hdim⟩
end Sequence

/-- Finite termination of iterated tilting: any valid cut `(α₀, γ, β₀)` with `γ ≠ 0` strengthens
to a dominating valid cut `(α, γ, β)` containing the original induced face with all coordinate
tilting quantities equal to zero. -/
theorem exists_terminal_tilted_cut [Fintype ι] {D : Set (ι → ℝ)}
    (hD : ∀ x ∈ D, IsBinaryVec x) (f : (ι → ℝ) → ℝ) {α₀ : ι → ℝ} {γ β₀ : ℝ} (hγ : γ ≠ 0)
    (hcut₀ : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α₀ γ β₀) :
    ∃ (α : ι → ℝ) (β : ℝ),
      IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β ∧
      inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α₀ γ β₀ ⊆
        inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β ∧
      (∀ p : (ι → ℝ) × ℝ, IsUnitIntervalVec p.1 →
        α ⬝ᵥ p.1 + γ * p.2 ≤ β → α₀ ⬝ᵥ p.1 + γ * p.2 ≤ β₀) ∧
      ∀ j : ι, ({x ∈ D | x j = 0}).Nonempty → ({x ∈ D | x j = 1}).Nonempty →
        tiltingQty D f α γ β j 0 = 0 ∧ tiltingQty D f α γ β j 1 = 0 := by
  classical
  set H := convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))
  generalize hk : Fintype.card ι - Module.finrank ℝ (vectorSpan ℝ (inducedFace H α₀ γ β₀)) = k
  induction k using Nat.strong_induction_on generalizing α₀ β₀ with
  | _ k ih =>
    by_cases hall : ∀ j : ι, ({x ∈ D | x j = 0}).Nonempty → ({x ∈ D | x j = 1}).Nonempty →
        tiltingQty D f α₀ γ β₀ j 0 = 0 ∧ tiltingQty D f α₀ γ β₀ j 1 = 0
    · exact ⟨α₀, β₀, hcut₀, subset_rfl, fun _ _ h ↦ h, hall⟩
    · push Not at hall; obtain ⟨j, h0, h1, hne⟩ := hall
      have ht₀ := tiltingQty_nonneg hD f h0 hcut₀; have ht₁ := tiltingQty_nonneg hD f h1 hcut₀
      have hpos : 0 < tiltingQty D f α₀ γ β₀ j 0 ∨ 0 < tiltingQty D f α₀ γ β₀ j 1 := by
        by_contra hnot; push Not at hnot
        exact hne (le_antisymm hnot.1 ht₀) (le_antisymm hnot.2 ht₁)
      let α₁ := tiltCoeff α₀ j (tiltingQty D f α₀ γ β₀ j 0) (tiltingQty D f α₀ γ β₀ j 1)
      let β₁ := tiltRhs β₀ (tiltingQty D f α₀ γ β₀ j 0)
      have hlt : Module.finrank ℝ (vectorSpan ℝ (inducedFace H α₀ γ β₀)) <
          Module.finrank ℝ (vectorSpan ℝ (inducedFace H α₁ γ β₁)) :=
        tilted_inducedFace_finrank_gt hD f h0 h1 hcut₀ hpos
      have hbound := finrank_vectorSpan_inducedFace_le H α₁ hγ β₁
      obtain ⟨α', β', hcut', hsub', hdom', hterm'⟩ :=
        ih (Fintype.card ι - Module.finrank ℝ (vectorSpan ℝ (inducedFace H α₁ γ β₁)))
          (by omega) (tilted_isHypographCut hD f hcut₀) rfl
      exact ⟨α', β', hcut', (inducedFace_subset_tilted hD f h0 h1 hcut₀).trans hsub',
        fun p hp h' ↦ tilted_cut_tighter_of_isUnitInterval ht₀ ht₁ hp (hdom' p hp h'), hterm'⟩
end IteratedTilting

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma fin2_mkCut {f : (Fin 2 → ℝ) → ℝ} {c : Fin 2 → ℝ} {β : ℝ}
    (hc : ∀ x : Fin 2 → ℝ, IsBinaryVec x → c ⬝ᵥ x + f x ≤ β) :
    IsHypographCut (convexHull ℝ (binaryHypograph {x | IsBinaryVec x}
      (fun u ↦ (f u : EReal)))) c 1 β := by
  rw [isHypographCut_convexHull_iff, isHypographCut_binaryHypograph_iff_binaryGraph zero_le_one]
  rintro ⟨x, z⟩ ⟨hxD, hz⟩; obtain rfl : z = f x := EReal.coe_eq_coe_iff.mp hz
  simpa only [one_mul] using hc x hxD

/-- Positive `[Nontrivial]` witness on `Fin 2 → ℝ`: tilting `z ≤ 1` on `{0, 1}^2` with
`f x = x 0` along coordinate `0` has `t₀ = 1 > 0` and lifts the face dimension from `1` to `2`. -/
theorem exists_strict_tilting_fin2 :
    ∃ (D : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (α : Fin 2 → ℝ) (γ β : ℝ) (j : Fin 2),
      (∀ x ∈ D, IsBinaryVec x) ∧ ({x ∈ D | x j = 0}).Nonempty ∧ ({x ∈ D | x j = 1}).Nonempty ∧
      IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β ∧
      0 < tiltingQty D f α γ β j 0 ∧
      Module.finrank ℝ (vectorSpan ℝ
        (inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β)) = 1 ∧
      Module.finrank ℝ (vectorSpan ℝ (inducedFace (convexHull ℝ
        (binaryHypograph D (fun u ↦ (f u : EReal))))
        (tiltCoeff α j (tiltingQty D f α γ β j 0) (tiltingQty D f α γ β j 1)) γ
        (tiltRhs β (tiltingQty D f α γ β j 0)))) = 2 := by
  let D : Set (Fin 2 → ℝ) := {x | IsBinaryVec x}
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0; let α : Fin 2 → ℝ := ![0, 0]
  have hD : ∀ x ∈ D, IsBinaryVec x := fun _ hx ↦ hx
  have h0 : ({x ∈ D | x 0 = 0}).Nonempty := ⟨![0, 0], fun i ↦ by fin_cases i <;> simp, by simp⟩
  have h1 : ({x ∈ D | x 0 = 1}).Nonempty := ⟨![1, 0], fun i ↦ by fin_cases i <;> simp, by simp⟩
  have hcut : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α 1 1 :=
    fin2_mkCut fun x hx ↦ by rcases hx 0 with h | h <;> simp [α, f, dotProduct, Fin.sum_univ_two, h]
  have ht₀ : 0 < tiltingQty D f α 1 1 0 0 := by
    obtain ⟨x, _, hx0, hval⟩ := exists_attains_tiltingQty hD f α 1 1 h0
    have hdot : α ⬝ᵥ x = 0 := by simp [α, dotProduct, Fin.sum_univ_two]
    linarith [show f x = 0 from hx0]
  have hge1 := one_le_finrank_vectorSpan_of_ne
    (S := inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α 1 1)
    (p := ((![1, 1] : Fin 2 → ℝ), (1 : ℝ))) (q := ((![1, 0] : Fin 2 → ℝ), (1 : ℝ)))
    ⟨subset_convexHull ℝ _ ⟨fun i ↦ by fin_cases i <;> simp, by simp [f]⟩,
      by simp [α, dotProduct, Fin.sum_univ_two]⟩
    ⟨subset_convexHull ℝ _ ⟨fun i ↦ by fin_cases i <;> simp, by simp [f]⟩,
      by simp [α, dotProduct, Fin.sum_univ_two]⟩
    (fun hEq ↦ by have := congrFun (congrArg Prod.fst hEq) 1; norm_num at this)
  have hlt := tilted_inducedFace_finrank_gt hD f h0 h1 hcut (Or.inl ht₀)
  have hle2 : Module.finrank ℝ (vectorSpan ℝ (inducedFace (convexHull ℝ
      (binaryHypograph D (fun u ↦ (f u : EReal))))
      (tiltCoeff α 0 (tiltingQty D f α 1 1 0 0) (tiltingQty D f α 1 1 0 1)) 1
      (tiltRhs 1 (tiltingQty D f α 1 1 0 0)))) ≤ 2 :=
    (finrank_vectorSpan_inducedFace_le _ _ one_ne_zero _).trans_eq (Fintype.card_fin 2)
  exact ⟨D, f, α, 1, 1, 0, hD, h0, h1, hcut, ht₀, by omega, by omega⟩

/-- Sharpness witness on `Fin 2 → ℝ`: vanishing of all tilting quantities `t_j^0 = t_j^1 = 0` does
not imply facet dimension (`z ≤ 0` on `{0, 1}^2` with `f(0,0) = f(1,1) = 0`, `f(1,0) = f(0,1) = -1`
has face dimension `1 < 2`). -/
theorem exists_zero_tilting_not_facet_fin2 :
    ∃ (D : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (α : Fin 2 → ℝ) (γ β : ℝ),
      (∀ x ∈ D, IsBinaryVec x) ∧ 0 < γ ∧
      IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β ∧
      (∀ j : Fin 2, tiltingQty D f α γ β j 0 = 0 ∧ tiltingQty D f α γ β j 1 = 0) ∧
      Module.finrank ℝ (vectorSpan ℝ (inducedFace (convexHull ℝ
        (binaryHypograph D (fun u ↦ (f u : EReal)))) α γ β)) < Fintype.card (Fin 2) := by
  let D : Set (Fin 2 → ℝ) := {x | IsBinaryVec x}
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ if x 0 = x 1 then 0 else -1; let α : Fin 2 → ℝ := ![0, 0]
  have hD : ∀ x ∈ D, IsBinaryVec x := fun _ hx ↦ hx
  have hcut : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal)))) α 1 0 :=
    fin2_mkCut fun x hx ↦ by
      rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;>
        simp [α, f, dotProduct, Fin.sum_univ_two, h0, h1]
  have hpos : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
      ![1, -1] 1 0 := fin2_mkCut fun x hx ↦ by
    rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;>
      simp [f, dotProduct, Fin.sum_univ_two, h0, h1]
  have hneg : IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
      ![-1, 1] 1 0 := fin2_mkCut fun x hx ↦ by
    rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;>
      simp [f, dotProduct, Fin.sum_univ_two, h0, h1]
  have h00 : (![0, 0] : Fin 2 → ℝ) ∈ D := fun i ↦ by fin_cases i <;> simp
  have h11 : (![1, 1] : Fin 2 → ℝ) ∈ D := fun i ↦ by fin_cases i <;> simp
  refine ⟨D, f, α, 1, 0, hD, zero_lt_one, hcut, fun j ↦ ?_, ?_⟩
  · fin_cases j <;> exact
      ⟨tiltingQty_eq_zero_of_mem_inducedFace hD f h00 (by simp) hcut
          ⟨subset_convexHull ℝ _ ⟨h00, le_rfl⟩, by simp [α, f, dotProduct, Fin.sum_univ_two]⟩,
       tiltingQty_eq_zero_of_mem_inducedFace hD f h11 (by simp) hcut
          ⟨subset_convexHull ℝ _ ⟨h11, le_rfl⟩, by simp [α, f, dotProduct, Fin.sum_univ_two]⟩⟩
  · have hle : vectorSpan ℝ (inducedFace (convexHull ℝ
        (binaryHypograph D (fun u ↦ (f u : EReal)))) α 1 0) ≤
        Submodule.span ℝ {((![1, 1] : Fin 2 → ℝ), (0 : ℝ))} := by
      have hcoord : ∀ p ∈ inducedFace (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
          α 1 0, p.1 0 = p.1 1 ∧ p.2 = 0 := fun p hp ↦ by
        have h1 := hpos p hp.1; have h2 := hneg p hp.1; have h3 := hp.2
        simp only [α, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, add_zero, one_mul, neg_mul] at h1 h2 h3; exact ⟨by linarith, by linarith⟩
      rw [vectorSpan_def, Submodule.span_le]; rintro v ⟨p, hp, q, hq, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨p.1 0 - q.1 0, Prod.ext (funext fun i ↦ ?_) ?_⟩
      · fin_cases i <;> simp [(hcoord p hp).1, (hcoord q hq).1]
      · simp [(hcoord p hp).2, (hcoord q hq).2]
    have hv : ((![1, 1] : Fin 2 → ℝ), (0 : ℝ)) ≠ 0 := fun h ↦ by
      have := congrFun (congrArg Prod.fst h) 0; norm_num at this
    simpa only [Fintype.card_fin] using Nat.lt_of_le_of_lt
      ((Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hv)) (by decide : 1 < 2)
end Witnesses
end Optimization.Bilevel
