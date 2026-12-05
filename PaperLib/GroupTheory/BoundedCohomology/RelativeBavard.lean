module

public import PaperLib.GroupTheory.BoundedCohomology.CommutatorLength

import PaperLib.GroupTheory.BoundedCohomology.BavardDuality
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Ambient Conjugation-Invariant Quasimorphisms and Relative Bavard Duality

This module develops Kawasaki–Kimura's theory of `G`-conjugation-invariant quasimorphisms on a
normal subgroup `N ⊴ G`, relative `(G, N)`-commutator length `cl_{G,N}` and stable relative
commutator length `scl_{G,N}` on `⁅⊤, N⁆`, the `G`-invariant Bavard duality theorem, and the
section-extension comparison theorem relating `scl_G` and `scl_{G,N}`.

## Main declarations

- `Group.IsConjInvariant`, `Group.invHomogeneousQuasimorphismSubmodule`, `Group.restrictHQMToInv`:
  ambient conjugation invariance on `N ⊴ G`, the real subspace `Q(N)^G` of `G`-invariant
  homogeneous quasimorphisms, and the restriction linear map `Q(G) →ₗ[ℝ] Q(N)^G`.
- `Group.instNormalRelCommutator`, `Group.relCommutator_le`, `Group.commutator_le_relCommutator`,
  `Group.relCommutator_le_commutator`, `Group.relCommutator_eq_of_perfect`,
  `Group.mem_relCommutator_iff_exists_list`, `Group.IsRelCommutatorProduct`,
  `Group.relCommutatorElement`, `Group.conjRelCommutator`, `Group.relCommutatorLength`,
  `Group.stableRelCommutatorLength`: relative `(G, N)`-commutator subgroup `⁅⊤, N⁆`, relative
  commutator length `cl_{G,N}`, and stable relative commutator length `scl_{G,N}`.
- `Group.IsHomogeneousQuasimorphism.abs_map_relCommutator_le`,
  `Group.IsHomogeneousQuasimorphism.abs_map_relCommutatorElement_le`,
  `Group.IsHomogeneousQuasimorphism.abs_map_le_two_mul_stableRelCommutatorLength`,
  `Group.IsHomogeneousQuasimorphism.div_two_mul_defect_le_stableRelCommutatorLength`:
  relative Bavard lower bound for `G`-invariant homogeneous quasimorphisms.
- `Group.exists_invHomogeneousQuasimorphism_of_pos`,
  `Group.stableRelCommutatorLength_eq_zero_of_forall_invHomogeneousQuasimorphism_eq_zero`,
  `Group.stableRelCommutatorLength_le_sSup_defect_pos_ennreal`,
  `Group.exists_extremal_invHomogeneousQuasimorphism_of_pos`,
  `Group.exists_extremal_invHomogeneousQuasimorphism_relCommutator_of_pos`,
  `Group.stableRelCommutatorLength_le_sSup_defect_pos`,
  `Group.stableRelCommutatorLength_eq_sSup_defect_pos`,
  `Group.stableRelCommutatorLength_eq_half_sSup_defect_le_one`:
  Hahn–Banach relative Bavard duality on `⁅⊤, N⁆` and exact duality on `N` when `⁅⊤, N⁆ = N`.
- `Group.exists_extend_homogeneousQuasimorphism_of_section`,
  `Group.stableCommutatorLength_le_stableRelCommutatorLength_and_le_two_mul`:
  extension of `G`-invariant homogeneous quasimorphisms along a section of `G → G ⧸ N` with defect
  factor at most `2`, and the resulting equivalence `scl_G ≤ scl_{G,N} ≤ 2 * scl_G`.
-/

@[expose] public section

open Filter Function Set
open scoped Topology commutatorElement

namespace Group

/-! ### Ambient conjugation invariance and `Q(N)^G` -/

section ConjInvariant

/-- A function `f : N → ℝ` on `N ⊴ G` is `G`-conjugation-invariant if `f (g x g⁻¹) = f x`. -/
def IsConjInvariant (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (f : N → ℝ) : Prop :=
  ∀ (g : G) (x : N), f ⟨g * (x : G) * g⁻¹, ‹N.Normal›.conj_mem x.1 x.2 g⟩ = f x

theorem isConjInvariant_def (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (f : N → ℝ) :
    IsConjInvariant G N f =
      ∀ (g : G) (x : N), f ⟨g * (x : G) * g⁻¹, ‹N.Normal›.conj_mem x.1 x.2 g⟩ = f x := rfl

/-- The zero function on `N ⊴ G` is `G`-conjugation-invariant. -/
theorem IsConjInvariant.zero (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :
    IsConjInvariant G N (0 : N → ℝ) := fun _ _ ↦ rfl

section ConjInvariantAPI
variable {G : Type*} [Group G]

@[simp, grind =] theorem isConjInvariant_iff {N : Subgroup G} [N.Normal] {f : N → ℝ} :
    IsConjInvariant G N f ↔
      ∀ (g : G) (x : N), f ⟨g * (x : G) * g⁻¹, ‹N.Normal›.conj_mem x.1 x.2 g⟩ = f x := Iff.rfl

/-- Sum of two `G`-conjugation-invariant functions on `N ⊴ G`. -/
theorem IsConjInvariant.add {N : Subgroup G} [N.Normal] {f₁ f₂ : N → ℝ}
    (hf₁ : IsConjInvariant G N f₁) (hf₂ : IsConjInvariant G N f₂) :
    IsConjInvariant G N (f₁ + f₂) := fun g x ↦ by simp only [Pi.add_apply, hf₁ g x, hf₂ g x]

/-- Real scalar multiple of a `G`-conjugation-invariant function on `N ⊴ G`. -/
theorem IsConjInvariant.smul {N : Subgroup G} [N.Normal] {f : N → ℝ} (c : ℝ)
    (hf : IsConjInvariant G N f) : IsConjInvariant G N (c • f) :=
  fun g x ↦ by simp only [Pi.smul_apply, smul_eq_mul, hf g x]

/-- Negation of a `G`-conjugation-invariant function on `N ⊴ G`. -/
theorem IsConjInvariant.neg {N : Subgroup G} [N.Normal] {f : N → ℝ} (hf : IsConjInvariant G N f) :
    IsConjInvariant G N (-f) := fun g x ↦ by simp only [Pi.neg_apply, hf g x]

/-- Difference of two `G`-conjugation-invariant functions on `N ⊴ G`. -/
theorem IsConjInvariant.sub {N : Subgroup G} [N.Normal] {f₁ f₂ : N → ℝ}
    (hf₁ : IsConjInvariant G N f₁) (hf₂ : IsConjInvariant G N f₂) :
    IsConjInvariant G N (f₁ - f₂) := fun g x ↦ by simp only [Pi.sub_apply, hf₁ g x, hf₂ g x]

/-- Every homogeneous quasimorphism on `G` restricts to a `G`-conjugation-invariant map on `N`. -/
theorem IsConjInvariant.of_restrict {N : Subgroup G} [N.Normal] {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) : IsConjInvariant G N (φ ∘ N.subtype) :=
  fun g x ↦ hφ.map_conj g (x : G)

end ConjInvariantAPI

/-- The `ℝ`-submodule `Q(N)^G` of `G`-conjugation-invariant homogeneous quasimorphisms on `N`. -/
def invHomogeneousQuasimorphismSubmodule (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :
    Submodule ℝ (N → ℝ) where
  carrier := {f | IsHomogeneousQuasimorphism f ∧ IsConjInvariant G N f}
  zero_mem' := ⟨(homogeneousQuasimorphismSubmodule N).zero_mem, IsConjInvariant.zero G N⟩
  add_mem' hf₁ hf₂ := ⟨(homogeneousQuasimorphismSubmodule N).add_mem hf₁.1 hf₂.1, hf₁.2.add hf₂.2⟩
  smul_mem' c _ hf := ⟨(homogeneousQuasimorphismSubmodule N).smul_mem c hf.1, hf.2.smul c⟩

theorem invHomogeneousQuasimorphismSubmodule_def (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :
    (invHomogeneousQuasimorphismSubmodule G N : Set (N → ℝ)) =
      {f | IsHomogeneousQuasimorphism f ∧ IsConjInvariant G N f} := rfl

@[simp, grind =] theorem mem_invHomogeneousQuasimorphismSubmodule_iff {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] (f : N → ℝ) :
    f ∈ invHomogeneousQuasimorphismSubmodule G N ↔
      IsHomogeneousQuasimorphism f ∧ IsConjInvariant G N f := Iff.rfl

/-- Canonical restriction linear map `i_Q^* : Q(G) →ₗ[ℝ] Q(N)^G`. -/
def restrictHQMToInv (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :
    homogeneousQuasimorphismSubmodule G →ₗ[ℝ] invHomogeneousQuasimorphismSubmodule G N where
  toFun φ := ⟨φ.1 ∘ N.subtype, φ.2.comp_monoidHom N.subtype, IsConjInvariant.of_restrict φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictHQMToInv_def (G : Type*) [Group G] (N : Subgroup G) [N.Normal]
    (φ : homogeneousQuasimorphismSubmodule G) :
    restrictHQMToInv G N φ =
      ⟨φ.1 ∘ N.subtype, φ.2.comp_monoidHom N.subtype, IsConjInvariant.of_restrict φ.2⟩ := rfl

@[simp, grind =] theorem restrictHQMToInv_apply {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (φ : homogeneousQuasimorphismSubmodule G) (x : N) :
    (restrictHQMToInv G N φ : N → ℝ) x = φ.1 (x : G) := rfl

end ConjInvariant

/-! ### Relative `(G, N)`-commutators, `cl_{G,N}`, and `scl_{G,N}` -/

section RelCommutatorDefs

/-- The relative commutator subgroup `⁅⊤, N⁆` of `N ⊴ G` is normal in `G`. -/
instance instNormalRelCommutator (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :
    (⁅(⊤ : Subgroup G), N⁆ : Subgroup G).Normal := Subgroup.commutator_normal ⊤ N

/-- For `N ⊴ G`, `⁅⊤, N⁆ ≤ N`. -/
theorem relCommutator_le (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :
    ⁅(⊤ : Subgroup G), N⁆ ≤ N := Subgroup.commutator_le_right ⊤ N

/-- For any subgroup `N ≤ G`, `⁅N, N⁆ ≤ ⁅⊤, N⁆`. -/
theorem commutator_le_relCommutator (G : Type*) [Group G] (N : Subgroup G) :
    ⁅N, N⁆ ≤ ⁅(⊤ : Subgroup G), N⁆ := Subgroup.commutator_mono le_top le_rfl

/-- For any subgroup `N ≤ G`, `⁅⊤, N⁆ ≤ commutator G`. -/
theorem relCommutator_le_commutator (G : Type*) [Group G] (N : Subgroup G) :
    ⁅(⊤ : Subgroup G), N⁆ ≤ _root_.commutator G := Subgroup.commutator_mono le_rfl le_top

/-- If `N ⊴ G` is perfect (`commutator N = ⊤`), then `⁅⊤, N⁆ = N`. -/
theorem relCommutator_eq_of_perfect (G : Type*) [Group G] (N : Subgroup G) [N.Normal]
    (hperf : _root_.commutator N = ⊤) : ⁅(⊤ : Subgroup G), N⁆ = N := by
  refine le_antisymm (relCommutator_le G N) ?_
  have hmap : ⁅N, N⁆ = N := by
    rw [← Subgroup.map_subtype_commutator N, hperf, Subgroup.map_top, N.range_subtype]
  exact hmap.symm.trans_le (commutator_le_relCommutator G N)

/-- A single `(G, N)`-commutator `⁅g, (x : G)⁆` bundled in `⁅⊤, N⁆`. -/
def relCommutatorElement (G : Type*) [Group G] (N : Subgroup G) (g : G) (x : N) :
    ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) :=
  ⟨⁅g, (x : G)⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) x.2⟩

theorem relCommutatorElement_def (G : Type*) [Group G] (N : Subgroup G) (g : G) (x : N) :
    relCommutatorElement G N g x =
      ⟨⁅g, (x : G)⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) x.2⟩ := rfl

@[simp, grind =] theorem coe_relCommutatorElement (G : Type*) [Group G] (N : Subgroup G) (g : G)
    (x : N) : (relCommutatorElement G N g x : G) = ⁅g, (x : G)⁆ := rfl

/-- Ambient conjugation of `x : ↥⁅⊤, N⁆` by `g : G` inside `⁅⊤, N⁆`. -/
def conjRelCommutator (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (g : G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) :=
  ⟨g * (x : G) * g⁻¹, (instNormalRelCommutator G N).conj_mem x.1 x.2 g⟩

theorem conjRelCommutator_def (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (g : G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    conjRelCommutator G N g x =
      ⟨g * (x : G) * g⁻¹, (instNormalRelCommutator G N).conj_mem x.1 x.2 g⟩ := rfl

@[simp, grind =] theorem coe_conjRelCommutator (G : Type*) [Group G] (N : Subgroup G) [N.Normal]
    (g : G) (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    (conjRelCommutator G N g x : G) = g * (x : G) * g⁻¹ := rfl

/-- `x : G` is a product of `k` relative `(G, N)`-commutators `⁅g_i, n_i⁆` (`n_i ∈ N`). -/
def IsRelCommutatorProduct (G : Type*) [Group G] (N : Subgroup G) (k : ℕ) (x : G) : Prop :=
  ∃ L : List (G × N), L.length = k ∧ (L.map fun p ↦ ⁅p.1, (p.2 : G)⁆).prod = x

theorem isRelCommutatorProduct_def (G : Type*) [Group G] (N : Subgroup G) (k : ℕ) (x : G) :
    IsRelCommutatorProduct G N k x =
      ∃ L : List (G × N), L.length = k ∧ (L.map fun p ↦ ⁅p.1, (p.2 : G)⁆).prod = x := rfl

/-- Relative `(G, N)`-commutator length `cl_{G,N}(x)` on `⁅⊤, N⁆`. -/
noncomputable def relCommutatorLength (G : Type*) [Group G] (N : Subgroup G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) : ℕ :=
  sInf {k : ℕ | IsRelCommutatorProduct G N k (x : G)}

theorem relCommutatorLength_def (G : Type*) [Group G] (N : Subgroup G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    relCommutatorLength G N x = sInf {k : ℕ | IsRelCommutatorProduct G N k (x : G)} := rfl

/-- Stable relative `(G, N)`-commutator length `scl_{G,N}(x) = inf_{n ≥ 1} cl_{G,N}(x ^ n) / n`. -/
noncomputable def stableRelCommutatorLength (G : Type*) [Group G] (N : Subgroup G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) : ℝ :=
  sInf ((fun n : ℕ ↦ (relCommutatorLength G N (x ^ n) : ℝ) / (n : ℝ)) '' Ici 1)

theorem stableRelCommutatorLength_def (G : Type*) [Group G] (N : Subgroup G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    stableRelCommutatorLength G N x =
      sInf ((fun n : ℕ ↦ (relCommutatorLength G N (x ^ n) : ℝ) / (n : ℝ)) '' Ici 1) := rfl

private lemma bddBelow_relCommutatorLength_div_range {G : Type*} [Group G] (N : Subgroup G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    BddBelow (range fun n : ℕ ↦ (relCommutatorLength G N (x ^ n) : ℝ) / (n : ℝ)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩

@[simp, grind =] theorem relCommutatorLength_one (G : Type*) [Group G] (N : Subgroup G) :
    relCommutatorLength G N 1 = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le ⟨[], rfl, rfl⟩

/-- Every single `(G, N)`-commutator has relative commutator length at most `1`. -/
theorem relCommutatorLength_relCommutatorElement_le_one (G : Type*) [Group G] (N : Subgroup G)
    (g : G) (x : N) : relCommutatorLength G N (relCommutatorElement G N g x) ≤ 1 :=
  Nat.sInf_le ⟨[(g, x)], rfl, by simp⟩

/-- Stable relative commutator length is nonnegative. -/
theorem stableRelCommutatorLength_nonneg (G : Type*) [Group G] (N : Subgroup G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) : 0 ≤ stableRelCommutatorLength G N x :=
  le_csInf ((nonempty_Ici (a := (1 : ℕ))).image _) (by rintro _ ⟨_, _, rfl⟩; positivity)

/-- For every `n ≥ 1`, `scl_{G,N}(x) ≤ cl_{G,N}(x ^ n) / n`. -/
theorem stableRelCommutatorLength_le_div (G : Type*) [Group G] (N : Subgroup G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) {n : ℕ} (hn : 1 ≤ n) :
    stableRelCommutatorLength G N x ≤ (relCommutatorLength G N (x ^ n) : ℝ) / (n : ℝ) :=
  csInf_le ((bddBelow_relCommutatorLength_div_range N x).mono (image_subset_range _ _)) ⟨n, hn, rfl⟩

/-- `scl_{G,N}(x) ≤ cl_{G,N}(x)` for all `x ∈ ⁅⊤, N⁆`. -/
theorem stableRelCommutatorLength_le_relCommutatorLength (G : Type*) [Group G] (N : Subgroup G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    stableRelCommutatorLength G N x ≤ relCommutatorLength G N x := by
  simpa using stableRelCommutatorLength_le_div G N x le_rfl

@[simp, grind =] theorem stableRelCommutatorLength_one (G : Type*) [Group G] (N : Subgroup G) :
    stableRelCommutatorLength G N 1 = 0 :=
  le_antisymm (by simpa using stableRelCommutatorLength_le_relCommutatorLength G N 1)
    (stableRelCommutatorLength_nonneg G N 1)

end RelCommutatorDefs

section RelCommutatorAPI
variable {G : Type*} [Group G]

@[simp, grind =] theorem conjRelCommutator_one {N : Subgroup G} [N.Normal] (g : G) :
    conjRelCommutator G N g 1 = 1 := by ext; simp

@[simp, grind =] theorem conjRelCommutator_mul {N : Subgroup G} [N.Normal] (g : G)
    (x y : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    conjRelCommutator G N g (x * y) = conjRelCommutator G N g x * conjRelCommutator G N g y := by
  ext; simp only [coe_conjRelCommutator, Subgroup.coe_mul]; group

@[simp, grind =] theorem conjRelCommutator_pow {N : Subgroup G} [N.Normal] (g : G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) (n : ℕ) :
    conjRelCommutator G N g (x ^ n) = conjRelCommutator G N g x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[grind =] theorem isRelCommutatorProduct_iff {N : Subgroup G} {k : ℕ} {x : G} :
    IsRelCommutatorProduct G N k x ↔
      ∃ L : List (G × N), L.length = k ∧ (L.map fun p ↦ ⁅p.1, (p.2 : G)⁆).prod = x := Iff.rfl

@[simp, grind =] theorem isRelCommutatorProduct_zero_iff {N : Subgroup G} {x : G} :
    IsRelCommutatorProduct G N 0 x ↔ x = 1 :=
  ⟨fun ⟨L, hL, hx⟩ ↦ by rw [← hx, List.length_eq_zero_iff.mp hL]; rfl, fun hx ↦ ⟨[], rfl, hx.symm⟩⟩

/-- Concatenating relative `(G, N)`-commutator products adds their lengths. -/
theorem IsRelCommutatorProduct.mul {N : Subgroup G} {k₁ k₂ : ℕ} {x₁ x₂ : G}
    (h₁ : IsRelCommutatorProduct G N k₁ x₁) (h₂ : IsRelCommutatorProduct G N k₂ x₂) :
    IsRelCommutatorProduct G N (k₁ + k₂) (x₁ * x₂) := by
  rcases h₁ with ⟨L₁, hL₁, rfl⟩; rcases h₂ with ⟨L₂, hL₂, rfl⟩
  exact ⟨L₁ ++ L₂, by simp [hL₁, hL₂], by simp⟩

/-- Padding with trivial relative commutators `⁅1, 1⁆ = 1` increases length. -/
theorem IsRelCommutatorProduct.mono {N : Subgroup G} {k m : ℕ} {x : G}
    (h : IsRelCommutatorProduct G N k x) (hle : k ≤ m) : IsRelCommutatorProduct G N m x := by
  have h1 : IsRelCommutatorProduct G N (m - k) (1 : G) :=
    ⟨List.replicate (m - k) (1, (1 : N)), by simp, by simp⟩
  simpa [Nat.add_sub_of_le hle] using h.mul h1

/-- For `N ⊴ G`, `IsRelCommutatorProduct G N k` is preserved under inversion. -/
theorem IsRelCommutatorProduct.inv {N : Subgroup G} [N.Normal] {k : ℕ} {x : G}
    (h : IsRelCommutatorProduct G N k x) : IsRelCommutatorProduct G N k x⁻¹ := by
  rcases h with ⟨L, rfl, rfl⟩
  refine ⟨(L.map fun p ↦ (p.1⁻¹, (⟨p.1 * (p.2 : G) * p.1⁻¹,
      ‹N.Normal›.conj_mem p.2.1 p.2.2 p.1⟩ : N))).reverse, by simp, ?_⟩
  induction L with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ih, mul_inv_rev]
    congr 1; simp only [commutatorElement_def]; group

/-- For `N ⊴ G`, `IsRelCommutatorProduct G N k` is preserved under ambient conjugation. -/
theorem IsRelCommutatorProduct.conj {N : Subgroup G} [N.Normal] {k : ℕ} {x : G}
    (h : IsRelCommutatorProduct G N k x) (g : G) :
    IsRelCommutatorProduct G N k (g * x * g⁻¹) := by
  rcases h with ⟨L, rfl, rfl⟩
  refine ⟨L.map fun p ↦ (g * p.1 * g⁻¹,
      (⟨g * (p.2 : G) * g⁻¹, ‹N.Normal›.conj_mem p.2.1 p.2.2 g⟩ : N)), by simp, ?_⟩
  induction L with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.prod_cons, ← conjugate_commutatorElement, ih]; group

/-- Every product of `k` relative `(G, N)`-commutators belongs to `⁅⊤, N⁆`. -/
theorem IsRelCommutatorProduct.mem_relCommutator {N : Subgroup G} {k : ℕ} {x : G}
    (h : IsRelCommutatorProduct G N k x) : x ∈ ⁅(⊤ : Subgroup G), N⁆ := by
  rcases h with ⟨L, rfl, rfl⟩
  induction L with
  | nil => simp
  | cons p _ ih =>
    exact Subgroup.mul_mem _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top p.1) p.2.2) ih

/-- Every product of `k` relative `(G, N)`-commutators is a product of `k` commutators in `G`. -/
theorem IsRelCommutatorProduct.isCommutatorProduct {N : Subgroup G} {k : ℕ} {x : G}
    (h : IsRelCommutatorProduct G N k x) : IsCommutatorProduct k x := by
  rcases h with ⟨L, hL, rfl⟩
  exact ⟨L.map fun p ↦ (p.1, (p.2 : G)), by simp [hL], by simp [Function.comp_def]⟩

/-- Every product of `k` commutators in `N` is a product of `k` relative `(G, N)`-commutators. -/
theorem IsRelCommutatorProduct.of_isCommutatorProduct_subgroup {N : Subgroup G} {k : ℕ} {x : N}
    (h : IsCommutatorProduct k x) : IsRelCommutatorProduct G N k (x : G) := by
  rcases h with ⟨L, rfl, rfl⟩
  refine ⟨L.map fun p ↦ ((p.1 : G), p.2), by simp, ?_⟩
  induction L with
  | nil => simp
  | cons p tl ih => simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]; rfl

/-- For `N ⊴ G`, `x ∈ ⁅⊤, N⁆` iff `x` is a finite product of relative `(G, N)`-commutators. -/
theorem mem_relCommutator_iff_exists_list {N : Subgroup G} [N.Normal] {x : G} :
    x ∈ ⁅(⊤ : Subgroup G), N⁆ ↔ ∃ L : List (G × N), (L.map fun p ↦ ⁅p.1, (p.2 : G)⁆).prod = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨L, hL⟩ ↦ IsRelCommutatorProduct.mem_relCommutator ⟨L, rfl, hL⟩⟩
  rw [Subgroup.commutator_def] at hx
  induction hx using Subgroup.closure_induction with
  | mem _ h => rcases h with ⟨g, _, y, hy, rfl⟩; exact ⟨[(g, ⟨y, hy⟩)], by simp⟩
  | one => exact ⟨[], by simp⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, rfl⟩; rcases ih₂ with ⟨L₂, rfl⟩; exact ⟨L₁ ++ L₂, by simp⟩
  | inv _ _ ih =>
    rcases ih with ⟨L, rfl⟩
    obtain ⟨L', -, hprod⟩ := IsRelCommutatorProduct.inv (N := N) ⟨L, rfl, rfl⟩
    exact ⟨L', hprod⟩

/-- For `N ⊴ G`, `x ∈ ⁅⊤, N⁆` iff `IsRelCommutatorProduct G N k x` for some `k : ℕ`. -/
theorem mem_relCommutator_iff_exists_isRelCommutatorProduct {N : Subgroup G} [N.Normal] {x : G} :
    x ∈ ⁅(⊤ : Subgroup G), N⁆ ↔ ∃ k : ℕ, IsRelCommutatorProduct G N k x :=
  mem_relCommutator_iff_exists_list.trans
    ⟨fun ⟨L, hL⟩ ↦ ⟨L.length, L, rfl, hL⟩, fun ⟨_, L, _, hL⟩ ↦ ⟨L, hL⟩⟩

/-- For `N ⊴ G`, `x : ↥⁅⊤, N⁆` is a product of `relCommutatorLength G N x` `(G, N)`-commutators. -/
theorem isRelCommutatorProduct_relCommutatorLength {N : Subgroup G} [N.Normal]
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    IsRelCommutatorProduct G N (relCommutatorLength G N x) (x : G) :=
  Nat.sInf_mem (s := {k : ℕ | IsRelCommutatorProduct G N k (x : G)})
    (mem_relCommutator_iff_exists_isRelCommutatorProduct.mp x.2)

/-- Witness list realizing `relCommutatorLength G N x` for `N ⊴ G`. -/
theorem exists_list_of_relCommutatorLength {N : Subgroup G} [N.Normal]
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    ∃ L : List (G × N), L.length = relCommutatorLength G N x ∧
      (L.map fun p ↦ ⁅p.1, (p.2 : G)⁆).prod = (x : G) :=
  isRelCommutatorProduct_iff.mp (isRelCommutatorProduct_relCommutatorLength x)

/-- Upper bound on `relCommutatorLength G N x` from any `IsRelCommutatorProduct`. -/
theorem relCommutatorLength_le_of_isRelCommutatorProduct {N : Subgroup G}
    {x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)} {k : ℕ} (h : IsRelCommutatorProduct G N k (x : G)) :
    relCommutatorLength G N x ≤ k := Nat.sInf_le h

/-- For `N ⊴ G`, `relCommutatorLength G N x ≤ k ↔ IsRelCommutatorProduct G N k x`. -/
theorem relCommutatorLength_le_iff {N : Subgroup G} [N.Normal]
    {x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)} {k : ℕ} :
    relCommutatorLength G N x ≤ k ↔ IsRelCommutatorProduct G N k (x : G) :=
  ⟨(isRelCommutatorProduct_relCommutatorLength x).mono,
    relCommutatorLength_le_of_isRelCommutatorProduct⟩

@[simp, grind =] theorem relCommutatorLength_eq_zero_iff {N : Subgroup G} [N.Normal]
    {x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)} : relCommutatorLength G N x = 0 ↔ x = 1 := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ h ▸ relCommutatorLength_one G N⟩
  have hp := isRelCommutatorProduct_relCommutatorLength x
  rwa [h, isRelCommutatorProduct_zero_iff] at hp

@[simp, grind =] theorem relCommutatorLength_inv {N : Subgroup G} [N.Normal]
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    relCommutatorLength G N x⁻¹ = relCommutatorLength G N x := by
  refine le_antisymm (relCommutatorLength_le_of_isRelCommutatorProduct
    (isRelCommutatorProduct_relCommutatorLength x).inv) ?_
  have hinv := (isRelCommutatorProduct_relCommutatorLength x⁻¹).inv
  simp only [Subgroup.coe_inv, inv_inv] at hinv
  exact relCommutatorLength_le_of_isRelCommutatorProduct hinv

@[simp, grind =] theorem relCommutatorLength_conj {N : Subgroup G} [N.Normal] (g : G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    relCommutatorLength G N (conjRelCommutator G N g x) = relCommutatorLength G N x := by
  refine le_antisymm (relCommutatorLength_le_of_isRelCommutatorProduct
    ((isRelCommutatorProduct_relCommutatorLength x).conj g)) ?_
  have hconj := (isRelCommutatorProduct_relCommutatorLength (conjRelCommutator G N g x)).conj g⁻¹
  rw [show g⁻¹ * (conjRelCommutator G N g x : G) * (g⁻¹)⁻¹ = (x : G) by
    simp [coe_conjRelCommutator, mul_assoc]] at hconj
  exact relCommutatorLength_le_of_isRelCommutatorProduct hconj

/-- Subadditivity of `relCommutatorLength` under multiplication in `⁅⊤, N⁆`. -/
theorem relCommutatorLength_mul_le {N : Subgroup G} [N.Normal]
    (x y : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    relCommutatorLength G N (x * y) ≤ relCommutatorLength G N x + relCommutatorLength G N y :=
  relCommutatorLength_le_of_isRelCommutatorProduct <|
    (isRelCommutatorProduct_relCommutatorLength x).mul
      (isRelCommutatorProduct_relCommutatorLength y)

/-- Subadditivity of `n ↦ (relCommutatorLength G N (x ^ n) : ℝ)` for `N ⊴ G`. -/
theorem subadditive_relCommutatorLength_pow {N : Subgroup G} [N.Normal]
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    Subadditive (fun n : ℕ ↦ (relCommutatorLength G N (x ^ n) : ℝ)) := fun m n ↦ by
  dsimp only; rw [pow_add]; exact_mod_cast relCommutatorLength_mul_le (x ^ m) (x ^ n)

/-- Ordinary commutator length in `G` is bounded above by `relCommutatorLength G N`. -/
theorem commutatorLength_le_relCommutatorLength {N : Subgroup G} [N.Normal]
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    commutatorLength ⟨x.1, relCommutator_le_commutator G N x.2⟩ ≤ relCommutatorLength G N x :=
  commutatorLength_le_of_isCommutatorProduct
    (isRelCommutatorProduct_relCommutatorLength x).isCommutatorProduct

/-- On `commutator N`, `relCommutatorLength G N` is bounded above by `commutatorLength` in `N`. -/
theorem relCommutatorLength_le_commutatorLength {N : Subgroup G} (x : _root_.commutator N) :
    relCommutatorLength G N
        ⟨(x.1 : G), commutator_le_relCommutator G N
          ((Subgroup.map_subtype_commutator N) ▸ Subgroup.mem_map_of_mem N.subtype x.2)⟩ ≤
      commutatorLength x :=
  relCommutatorLength_le_of_isRelCommutatorProduct
    (IsRelCommutatorProduct.of_isCommutatorProduct_subgroup
      (isCommutatorProduct_commutatorLength x))

/-- By Fekete's lemma, `cl_{G,N}(x ^ n) / n → scl_{G,N}(x)` as `n → ∞` for `N ⊴ G`. -/
theorem tendsto_stableRelCommutatorLength {N : Subgroup G} [N.Normal]
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    Tendsto (fun n : ℕ ↦ (relCommutatorLength G N (x ^ n) : ℝ) / (n : ℝ)) atTop
      (𝓝 (stableRelCommutatorLength G N x)) := by
  have hsub := subadditive_relCommutatorLength_pow x
  have hlim : hsub.lim = stableRelCommutatorLength G N x := by
    rw [Subadditive.lim, stableRelCommutatorLength_def]
  exact hlim ▸ hsub.tendsto_lim (bddBelow_relCommutatorLength_div_range N x)

@[simp, grind =] theorem stableRelCommutatorLength_inv {N : Subgroup G} [N.Normal]
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    stableRelCommutatorLength G N x⁻¹ = stableRelCommutatorLength G N x := by
  have hpow : ∀ n : ℕ, relCommutatorLength G N (x⁻¹ ^ n) = relCommutatorLength G N (x ^ n) :=
    fun n ↦ by rw [inv_pow, relCommutatorLength_inv]
  simp only [stableRelCommutatorLength_def, hpow]

@[simp, grind =] theorem stableRelCommutatorLength_conj {N : Subgroup G} [N.Normal] (g : G)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    stableRelCommutatorLength G N (conjRelCommutator G N g x) =
      stableRelCommutatorLength G N x := by
  have hpow : ∀ n : ℕ, relCommutatorLength G N (conjRelCommutator G N g x ^ n) =
      relCommutatorLength G N (x ^ n) :=
    fun n ↦ by rw [← conjRelCommutator_pow, relCommutatorLength_conj]
  simp only [stableRelCommutatorLength_def, hpow]

@[simp, grind =] theorem stableRelCommutatorLength_pow {N : Subgroup G} [N.Normal]
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) (k : ℕ) :
    stableRelCommutatorLength G N (x ^ k) = (k : ℝ) * stableRelCommutatorLength G N x := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have ht_sub : Tendsto
        (fun n : ℕ ↦ (relCommutatorLength G N (x ^ (k * n)) : ℝ) / ((k * n : ℕ) : ℝ))
        atTop (𝓝 (stableRelCommutatorLength G N x)) :=
      (tendsto_stableRelCommutatorLength x).comp
        (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left k h)
          fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hk_pos⟩)
    refine tendsto_nhds_unique (tendsto_stableRelCommutatorLength (x ^ k))
      ((ht_sub.const_mul (k : ℝ)).congr' ?_)
    refine (eventually_gt_atTop 0).mono fun n _ ↦ ?_
    dsimp only; rw [← pow_mul, Nat.cast_mul]; have hk0 : (k : ℝ) ≠ 0 := hkR.ne'; field_simp

@[simp, grind =] theorem stableRelCommutatorLength_zpow {N : Subgroup G} [N.Normal]
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) (k : ℤ) :
    stableRelCommutatorLength G N (x ^ k) = |(k : ℝ)| * stableRelCommutatorLength G N x := by
  cases k with
  | ofNat n => simp [abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  | negSucc n =>
    rw [zpow_negSucc, stableRelCommutatorLength_inv, stableRelCommutatorLength_pow,
      show ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

/-- For `N ⊴ G`, `scl_G(x) ≤ scl_{G,N}(x)` for all `x ∈ ⁅⊤, N⁆`. -/
theorem stableCommutatorLength_le_stableRelCommutatorLength {N : Subgroup G} [N.Normal]
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    stableCommutatorLength ⟨x.1, relCommutator_le_commutator G N x.2⟩ ≤
      stableRelCommutatorLength G N x := by
  refine le_of_tendsto_of_tendsto
    (tendsto_stableCommutatorLength ⟨x.1, relCommutator_le_commutator G N x.2⟩)
    (tendsto_stableRelCommutatorLength x) ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  dsimp only; refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [show (⟨x.1, relCommutator_le_commutator G N x.2⟩ : _root_.commutator G) ^ n =
      ⟨(x ^ n).1, relCommutator_le_commutator G N (x ^ n).2⟩ by ext; simp]
  exact_mod_cast commutatorLength_le_relCommutatorLength (x ^ n)

/-- For `N ⊴ G`, `scl_{G,N}(x) ≤ scl_N(x)` for all `x ∈ commutator N`. -/
theorem stableRelCommutatorLength_le_stableCommutatorLength {N : Subgroup G} [N.Normal]
    (x : _root_.commutator N) :
    stableRelCommutatorLength G N
        ⟨(x.1 : G), commutator_le_relCommutator G N
          ((Subgroup.map_subtype_commutator N) ▸ Subgroup.mem_map_of_mem N.subtype x.2)⟩ ≤
      stableCommutatorLength x := by
  let x' : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) := ⟨(x.1 : G), commutator_le_relCommutator G N
    ((Subgroup.map_subtype_commutator N) ▸ Subgroup.mem_map_of_mem N.subtype x.2)⟩
  refine le_of_tendsto_of_tendsto (tendsto_stableRelCommutatorLength x')
    (tendsto_stableCommutatorLength x) ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  dsimp only; refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [show x' ^ n = ⟨((x ^ n).1 : G), commutator_le_relCommutator G N
      ((Subgroup.map_subtype_commutator N) ▸ Subgroup.mem_map_of_mem N.subtype (x ^ n).2)⟩ by
    ext; simp [x']]
  exact_mod_cast relCommutatorLength_le_commutatorLength (G := G) (N := N) (x ^ n)

end RelCommutatorAPI

/-! ### Relative Bavard lower bound -/

section LowerBound
variable {G : Type*} [Group G]

/-- Single `(G, N)`-commutator defect bound: for any `G`-conjugation-invariant homogeneous
quasimorphism `φ` on `N ⊴ G`, `|φ ⁅g, x⁆| ≤ quasimorphismDefect φ`. -/
theorem IsHomogeneousQuasimorphism.abs_map_relCommutator_le {N : Subgroup G} [N.Normal]
    {φ : N → ℝ} (hφ : IsHomogeneousQuasimorphism φ) (hinv : IsConjInvariant G N φ)
    (g : G) (x : N) :
    |φ ⟨⁅g, (x : G)⁆, relCommutator_le G N (relCommutatorElement G N g x).2⟩| ≤
      quasimorphismDefect φ := by
  let cx : N := ⟨g * (x : G) * g⁻¹, ‹N.Normal›.conj_mem x.1 x.2 g⟩
  have hprod : (⟨⁅g, (x : G)⁆, relCommutator_le G N (relCommutatorElement G N g x).2⟩ : N) =
      cx * x⁻¹ := Subtype.ext (by simp [cx, commutatorElement_def, mul_assoc])
  have hstep := hφ.1.abs_map_mul_sub_le cx x⁻¹
  rw [← hprod, hinv g x, hφ.2.map_inv x] at hstep
  simpa [sub_neg_eq_add] using hstep

/-- Single `(G, ⁅⊤, N⁆)`-commutator defect bound on `Γ = ⁅⊤, N⁆`: for `φ ∈ Q(⁅⊤, N⁆)^G`,
`g : G`, and `u : ↥⁅⊤, N⁆`, `|φ ⁅g, u⁆| ≤ quasimorphismDefect φ`. -/
theorem IsHomogeneousQuasimorphism.abs_map_relCommutatorElement_le {N : Subgroup G} [N.Normal]
    {φ : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) → ℝ} (hφ : IsHomogeneousQuasimorphism φ)
    (hinv : IsConjInvariant G ⁅(⊤ : Subgroup G), N⁆ φ) (g : G)
    (u : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    |φ (relCommutatorElement G N g ⟨u.1, relCommutator_le G N u.2⟩)| ≤ quasimorphismDefect φ := by
  have hprod : relCommutatorElement G N g ⟨u.1, relCommutator_le G N u.2⟩ =
      conjRelCommutator G N g u * u⁻¹ := Subtype.ext (by simp [commutatorElement_def, mul_assoc])
  have hstep := hφ.1.abs_map_mul_sub_le (conjRelCommutator G N g u) u⁻¹
  rw [← hprod, show φ (conjRelCommutator G N g u) = φ u from hinv g u, hφ.2.map_inv u] at hstep
  simpa [sub_neg_eq_add] using hstep

private lemma abs_map_le_two_mul_relCommutatorLength_of_bound {N : Subgroup G} [N.Normal]
    {φ : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) → ℝ} (hφ : IsHomogeneousQuasimorphism φ)
    {C : ℝ} (hC : 0 ≤ C) (hD : quasimorphismDefect φ ≤ C)
    (hcomm : ∀ (g : G) (y : N), |φ (relCommutatorElement G N g y)| ≤ C)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    |φ x| ≤ 2 * C * relCommutatorLength G N x := by
  by_cases hx : x = 1
  · subst hx; simp [hφ.2.map_one]
  · obtain ⟨L, hlen, hprod⟩ := exists_list_of_relCommutatorLength x
    have hL : L ≠ [] := fun hemp ↦
      hx (relCommutatorLength_eq_zero_iff.mp (by rw [← hlen, hemp, List.length_nil]))
    let cs : List ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) :=
      L.map fun p ↦ relCommutatorElement G N p.1 p.2
    have hcs_prod : cs.prod = x := Subtype.ext (by
      rw [← hprod, show (cs.prod : G) = (Subgroup.subtype ⁅(⊤ : Subgroup G), N⁆) cs.prod from rfl,
        map_list_prod]; simp [cs, Function.comp_def])
    have h1 := (hφ.1.isQuasimorphismWith_quasimorphismDefect.mono hD).abs_map_list_prod_sub_sum_le
      (l := cs) (by simp [cs, hL])
    have hsum : ∀ K : List (G × N),
        |((K.map fun p ↦ relCommutatorElement G N p.1 p.2).map φ).sum| ≤ (K.length : ℝ) * C := by
      intro K; induction K with
      | nil => simp
      | cons p K ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        exact (abs_add_le _ _).trans ((add_le_add (hcomm p.1 p.2) ih).trans_eq (by ring))
    have hlen_sub : ((cs.length - 1 : ℕ) : ℝ) ≤ (L.length : ℝ) := by
      simp only [cs, List.length_map]; exact_mod_cast Nat.sub_le L.length 1
    rw [← hlen, ← hcs_prod]
    refine (show |φ cs.prod| ≤ |φ cs.prod - (cs.map φ).sum| + |(cs.map φ).sum| by
      simpa using abs_add_le (φ cs.prod - (cs.map φ).sum) (cs.map φ).sum).trans ?_
    exact (add_le_add (h1.trans (mul_le_mul_of_nonneg_right hlen_sub hC))
      (hsum L)).trans_eq (by ring)

private lemma abs_map_le_two_mul_stableRelCommutatorLength_of_bound {N : Subgroup G} [N.Normal]
    {φ : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) → ℝ} (hφ : IsHomogeneousQuasimorphism φ)
    {C : ℝ} (hC : 0 ≤ C) (hD : quasimorphismDefect φ ≤ C)
    (hcomm : ∀ (g : G) (y : N), |φ (relCommutatorElement G N g y)| ≤ C)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    |φ x| ≤ 2 * C * stableRelCommutatorLength G N x := by
  refine ge_of_tendsto ((tendsto_stableRelCommutatorLength x).const_mul (2 * C))
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : 0 < (n : ℝ) := by positivity
  change |φ x| ≤ 2 * C * ((relCommutatorLength G N (x ^ n) : ℝ) / (n : ℝ))
  rw [← mul_div_assoc, le_div_iff₀ hn_pos, mul_comm |φ x|, ← abs_of_pos hn_pos, ← abs_mul,
    ← hφ.2.map_pow x n]
  exact abs_map_le_two_mul_relCommutatorLength_of_bound hφ hC hD hcomm (x ^ n)

/-- Relative Bavard lower bound: for any `G`-conjugation-invariant homogeneous quasimorphism `φ` on
`N ⊴ G` and `x ∈ ⁅⊤, N⁆`, `|φ x| ≤ 2 * quasimorphismDefect φ * stableRelCommutatorLength G N x`. -/
theorem IsHomogeneousQuasimorphism.abs_map_le_two_mul_stableRelCommutatorLength
    {N : Subgroup G} [N.Normal] {φ : N → ℝ} (hφ : IsHomogeneousQuasimorphism φ)
    (hinv : IsConjInvariant G N φ) (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    |φ ⟨x.1, relCommutator_le G N x.2⟩| ≤
      2 * quasimorphismDefect φ * stableRelCommutatorLength G N x := by
  let ι : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) →* N := Subgroup.inclusion (relCommutator_le G N)
  exact abs_map_le_two_mul_stableRelCommutatorLength_of_bound
    (hφ.comp_monoidHom ι) (quasimorphismDefect_nonneg φ)
    (quasimorphismDefect_comp_monoidHom_le hφ.1 ι)
    (fun g y ↦ hφ.abs_map_relCommutator_le hinv g y) x

/-- Division form of the relative Bavard lower bound: for `φ ∈ Q(N)^G` with
`0 < quasimorphismDefect φ` and `x ∈ ⁅⊤, N⁆`,
`|φ x| / (2 * quasimorphismDefect φ) ≤ stableRelCommutatorLength G N x`. -/
theorem IsHomogeneousQuasimorphism.div_two_mul_defect_le_stableRelCommutatorLength
    {N : Subgroup G} [N.Normal] {φ : N → ℝ} (hφ : IsHomogeneousQuasimorphism φ)
    (hinv : IsConjInvariant G N φ) (hD : 0 < quasimorphismDefect φ)
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    |φ ⟨x.1, relCommutator_le G N x.2⟩| / (2 * quasimorphismDefect φ) ≤
      stableRelCommutatorLength G N x := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact hφ.abs_map_le_two_mul_stableRelCommutatorLength hinv x

end LowerBound

/-! ### `G`-invariant Bavard duality -/

section RelativeBavardDuality

private lemma exists_int_approx_rel {ι α : Type*} (gen : ι → α →₀ ℤ) (v₀ : α →₀ ℤ)
    (c : ι →₀ ℝ) {ε : ℝ} (hε : 0 < ε) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hrel : ∀ a : α, ∑ i ∈ c.support, c i * (gen i a : ℝ) = v₀ a) :
    ∃ (M_den : ℕ) (z : ι → ℤ), 1 ≤ M_den ∧
      (∑ i ∈ c.support, w i * ((z i).natAbs : ℝ)) ≤
        (M_den : ℝ) * ((∑ i ∈ c.support, w i * |c i|) + ε) ∧
      ∑ i ∈ c.support, z i • gen i = (M_den : ℤ) • v₀ := by
  classical
  let s := c.support
  let U : Submodule ℚ ℝ := Submodule.span ℚ (insert (1 : ℝ) ((s.image c) : Set ℝ))
  have : FiniteDimensional ℚ U := Module.Finite.span_of_finite ℚ ((s.image c).finite_toSet.insert 1)
  let u1 : U := ⟨1, Submodule.subset_span (Set.mem_insert 1 _)⟩
  have hli : LinearIndepOn ℚ id ({u1} : Set U) := by
    rw [linearIndepOn_singleton_iff]; exact fun h ↦ one_ne_zero (congrArg Subtype.val h)
  let B := Module.Basis.extend hli
  let : Fintype (hli.extend (Set.subset_univ _)) := FiniteDimensional.fintypeBasisIndex B
  let uc : ι → U := fun i ↦ ⟨c i, if hi : i ∈ s then Submodule.subset_span
    (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))
    else by rw [Finsupp.notMem_support_iff.mp hi]; exact U.zero_mem⟩
  let M : ℝ := 1 + ∑ i ∈ s, ∑ b, |(B.repr (uc i) b : ℝ)|
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hδ : 0 < ε / M := div_pos hε hM
  choose f hf1 hf2 using fun b : hli.extend (Set.subset_univ _) ↦
    show ∃ q : ℚ, (b.1 = u1 → q = 1) ∧ |(q : ℝ) - (b.1 : ℝ)| ≤ ε / M by
      by_cases hb : b.1 = u1
      · exact ⟨1, fun _ ↦ rfl, by rw [hb]; change |((1 : ℚ) : ℝ) - 1| ≤ ε / M; simp [hδ.le]⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (show (b.1 : ℝ) - ε / M < (b.1 : ℝ) + ε / M by linarith)
        exact ⟨q, fun h ↦ (hb h).elim, (abs_lt.mpr ⟨by linarith, by linarith⟩).le⟩
  let L : U →ₗ[ℚ] ℚ := B.constr ℚ f
  have hL1 : L u1 = 1 := by
    let idx1 : hli.extend (Set.subset_univ _) := ⟨u1, hli.subset_extend _ (Set.mem_singleton u1)⟩
    rw [show u1 = B idx1 from (Module.Basis.extend_apply_self hli idx1).symm,
      Module.Basis.constr_basis]; exact hf1 idx1 rfl
  let q : ι → ℚ := fun i ↦ L (uc i)
  let M_den : ℕ := ∏ i ∈ s, (q i).den
  have hM_den : 0 < M_den := Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  let z : ι → ℤ := fun i ↦ ((M_den : ℚ) * q i).num
  have hz : ∀ i ∈ s, (z i : ℚ) = (M_den : ℚ) * q i := fun i hi ↦ by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ (q j).den) hi
    have hmul : (M_den : ℚ) * q i = ((k : ℤ) * (q i).num : ℤ) := by
      rw [show M_den = (q i).den * k from hk, Nat.cast_mul, mul_comm ((q i).den : ℚ),
        mul_assoc, Rat.den_mul_eq_num]; push_cast; ring
    dsimp only [z]; rw [hmul, Rat.num_intCast]
  refine ⟨M_den, z, hM_den, ?_, Finsupp.ext fun a ↦ ?_⟩
  · have hterm : ∀ i ∈ s, w i * ((z i).natAbs : ℝ) ≤
        (M_den : ℝ) * (w i * |c i| + (∑ b, |(B.repr (uc i) b : ℝ)|) * (ε / M)) := fun i hi ↦ by
      have hrepr : uc i = ∑ b, B.repr (uc i) b • B b := (B.sum_repr (uc i)).symm
      have hq_err : |(q i : ℝ) - c i| ≤ (∑ b, |(B.repr (uc i) b : ℝ)|) * (ε / M) := by
        have hL_eq : q i = ∑ b, B.repr (uc i) b * f b := by
          change L (uc i) = _; conv_lhs => rw [hrepr]
          simp [L, smul_eq_mul]
        have hx_eq : c i = ∑ b, (B.repr (uc i) b : ℝ) * ((B b : U) : ℝ) :=
          (congrArg U.subtype hrepr).trans ((map_sum U.subtype _ _).trans
            (Finset.sum_congr rfl fun b _ ↦ by simp [Rat.smul_def]))
        rw [hL_eq, hx_eq, Rat.cast_sum]
        simp only [Rat.cast_mul, ← Finset.sum_sub_distrib, ← mul_sub]
        refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans_eq (Finset.sum_mul _ _ _).symm
        exact Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul, Module.Basis.extend_apply_self]
          exact mul_le_mul_of_nonneg_left (hf2 b) (abs_nonneg _)
      have hq_le : |(q i : ℝ)| ≤ |c i| + (∑ b, |(B.repr (uc i) b : ℝ)|) * (ε / M) := by
        have htri := abs_add_le ((q i : ℝ) - c i) (c i); rw [sub_add_cancel] at htri; linarith
      have hw_err : w i * ((∑ b, |(B.repr (uc i) b : ℝ)|) * (ε / M)) ≤
          1 * ((∑ b, |(B.repr (uc i) b : ℝ)|) * (ε / M)) :=
        mul_le_mul_of_nonneg_right (hw i).2
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hδ.le)
      have hcr : ((z i : ℤ) : ℝ) = (M_den : ℝ) * (q i : ℝ) := by exact_mod_cast hz i hi
      rw [show ((z i).natAbs : ℝ) = |((z i : ℤ) : ℝ)| by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast], hcr, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg M_den), mul_left_comm (w i) (M_den : ℝ)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hq_le (hw i).1).trans (by linarith)) (Nat.cast_nonneg M_den)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hδ.le).trans_eq
        (mul_div_cancel₀ ε hM.ne'))) (Nat.cast_nonneg M_den)
  · simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    apply Int.cast_injective (α := ℚ)
    have hU : (∑ i ∈ s, gen i a • uc i) = v₀ a • u1 := Subtype.ext (by
      change U.subtype (∑ i ∈ s, gen i a • uc i) = U.subtype (v₀ a • u1)
      rw [map_sum, map_zsmul, show U.subtype u1 = 1 from rfl, zsmul_eq_mul, mul_one, ← hrel a]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [uc, mul_comm])
    have hM_eq := congrArg ((M_den : ℚ) * L ·) hU
    simp only [map_sum, map_zsmul, zsmul_eq_mul, hL1, mul_one, Finset.mul_sum] at hM_eq
    push_cast; exact (Finset.sum_congr rfl fun i hi ↦ by rw [hz i hi]; ring).trans hM_eq

private noncomputable def wordAbRel {α : Type*} : FreeGroup α →* Multiplicative (α →₀ ℤ) :=
  FreeGroup.lift fun x ↦ Multiplicative.ofAdd (Finsupp.single x 1)

private lemma mem_commutator_freeGroup_of_wordAbRel {α : Type*} {w : FreeGroup α}
    (hw : Multiplicative.toAdd (wordAbRel w) = 0) : w ∈ _root_.commutator (FreeGroup α) := by
  let f : (α →₀ ℤ) →+ Additive (Group.Abelianization (FreeGroup α)) :=
    Finsupp.liftAddHom fun x ↦
      zmultiplesHom _ (Additive.ofMul (Group.Abelianization.of (FreeGroup.of x)))
  have hcomp : ∀ v : FreeGroup α,
      Additive.toMul (f (Multiplicative.toAdd (wordAbRel v))) = Group.Abelianization.of v :=
        fun v ↦ by
    induction v using FreeGroup.induction_on with
    | one => simp [wordAbRel]
    | of x => simp [f, wordAbRel]
    | inv_of x ih => rw [map_inv, toAdd_inv, map_neg, toMul_neg, ih, map_inv]
    | mul u v ihu ihv => rw [map_mul, toAdd_mul, map_add, toMul_add, ihu, ihv, map_mul]
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, ← hcomp w, hw]; simp

private lemma toAdd_wordAbRel_list_prod {α ι : Type*} (l : List ι) (f : ι → FreeGroup α) :
    Multiplicative.toAdd (wordAbRel (l.map f).prod) =
      (l.map fun i ↦ Multiplicative.toAdd (wordAbRel (f i))).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, List.prod_cons, map_mul, toAdd_mul, ih, List.map_cons, List.sum_cons]

private lemma cast_single_eq_rel {α : Type*} (a z : α) (c : ℤ) :
    (Finsupp.single a c z : ℝ) = Finsupp.single a (c : ℝ) z := by by_cases h : a = z <;> simp [h]

private noncomputable def relBarNorm {α β : Type*} (ξ : (α ⊕ β) →₀ ℝ) : ℝ :=
  ξ.sum fun i v ↦ if i.isLeft then |v| else 0

private lemma relBarNorm_nonneg {α β : Type*} (ξ : (α ⊕ β) →₀ ℝ) : 0 ≤ relBarNorm ξ :=
  Finset.sum_nonneg fun i _ ↦ by cases i <;> simp [abs_nonneg]

private lemma relBarNorm_add_le {α β : Type*} (ξ₁ ξ₂ : (α ⊕ β) →₀ ℝ) :
    relBarNorm (ξ₁ + ξ₂) ≤ relBarNorm ξ₁ + relBarNorm ξ₂ := by
  classical
  let s := ξ₁.support ∪ ξ₂.support
  have hsub : ∀ ξ : (α ⊕ β) →₀ ℝ, ξ.support ⊆ s →
      relBarNorm ξ = ∑ i ∈ s, if i.isLeft then |ξ i| else 0 := fun ξ hs ↦
    Finsupp.sum_of_support_subset ξ hs _ fun i _ ↦ by simp
  rw [hsub _ Finsupp.support_add, hsub _ Finset.subset_union_left,
    hsub _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by cases i <;> simp [abs_add_le]

private lemma relBarNorm_smul {α β : Type*} (c : ℝ) (ξ : (α ⊕ β) →₀ ℝ) :
    relBarNorm (c • ξ) = |c| * relBarNorm ξ := by
  classical
  rw [relBarNorm, Finsupp.sum_of_support_subset (c • ξ) Finsupp.support_smul _ (by simp),
    relBarNorm, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by cases i <;> simp [abs_mul]

private lemma relBarNorm_neg {α β : Type*} (ξ : (α ⊕ β) →₀ ℝ) :
    relBarNorm (-ξ) = relBarNorm ξ := by simpa using relBarNorm_smul (-1) ξ

private lemma relBarNorm_single {α β : Type*} (i : α ⊕ β) (c : ℝ) :
    relBarNorm (Finsupp.single i c) = if i.isLeft then |c| else 0 :=
  Finsupp.sum_single_index (by simp)

variable {G : Type*} [Group G]

private abbrev RelChainIdx (N : Subgroup G) :=
  (↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) × ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) ⊕
    ((↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) × ℤ) ⊕ (G × ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)))

private noncomputable def relChainGenInt {N : Subgroup G} [N.Normal] :
    RelChainIdx N → ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) →₀ ℤ
  | Sum.inl p => Finsupp.single p.2 1 - Finsupp.single (p.1 * p.2) 1 + Finsupp.single p.1 1
  | Sum.inr (Sum.inl (u, k)) => k • Finsupp.single u 1 - Finsupp.single (u ^ k) 1
  | Sum.inr (Sum.inr (g, u)) => Finsupp.single (conjRelCommutator G N g u) 1 - Finsupp.single u 1

private noncomputable def relChainGenReal {N : Subgroup G} [N.Normal] (i : RelChainIdx N) :
    ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) →₀ ℝ :=
  (relChainGenInt i).mapRange Int.cast Int.cast_zero

private noncomputable def relChainLin {N : Subgroup G} [N.Normal] :
    (RelChainIdx N →₀ ℝ) →ₗ[ℝ] (↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) →₀ ℝ) :=
  Finsupp.linearCombination ℝ relChainGenReal

private lemma relChainGenReal_inl {N : Subgroup G} [N.Normal]
    (x y : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) : relChainGenReal (Sum.inl (x, y)) =
      Finsupp.single y (1 : ℝ) - Finsupp.single (x * y) 1 + Finsupp.single x 1 := by
  ext z; simp [relChainGenReal, relChainGenInt, cast_single_eq_rel]

private lemma relChainGenReal_pow {N : Subgroup G} [N.Normal]
    (u : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) (k : ℤ) :
    relChainGenReal (Sum.inr (Sum.inl (u, k))) =
      (k : ℝ) • Finsupp.single u 1 - Finsupp.single (u ^ k) 1 := by
  ext z; simp [relChainGenReal, relChainGenInt, cast_single_eq_rel]

private lemma relChainGenReal_conj {N : Subgroup G} [N.Normal] (g : G)
    (u : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    relChainGenReal (Sum.inr (Sum.inr (g, u))) =
      Finsupp.single (conjRelCommutator G N g u) (1 : ℝ) - Finsupp.single u 1 := by
  ext z; simp [relChainGenReal, relChainGenInt, cast_single_eq_rel]

private def relChainGenWord {N : Subgroup G} [N.Normal] :
    RelChainIdx N → FreeGroup ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)
  | Sum.inl p => FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of (p.1 * p.2))⁻¹
  | Sum.inr (Sum.inl (u, k)) => FreeGroup.of u ^ k * (FreeGroup.of (u ^ k))⁻¹
  | Sum.inr (Sum.inr (g, u)) => FreeGroup.of (conjRelCommutator G N g u) * (FreeGroup.of u)⁻¹

private lemma toAdd_wordAbRel_relChainGenWord {N : Subgroup G} [N.Normal] (i : RelChainIdx N) :
    Multiplicative.toAdd (wordAbRel (relChainGenWord i)) = relChainGenInt i := by
  rcases i with p | (⟨u, k⟩ | ⟨g, u⟩)
  · simp only [relChainGenWord, map_mul, map_inv, wordAbRel, FreeGroup.lift_apply_of, toAdd_mul,
      toAdd_inv, toAdd_ofAdd, relChainGenInt]; abel
  · simp only [relChainGenWord, map_mul, map_zpow, map_inv, wordAbRel, FreeGroup.lift_apply_of,
      toAdd_mul, toAdd_zpow, toAdd_inv, relChainGenInt, sub_eq_add_neg]; rfl
  · simp only [relChainGenWord, map_mul, map_inv, wordAbRel, FreeGroup.lift_apply_of, toAdd_mul,
      toAdd_inv, toAdd_ofAdd, relChainGenInt, sub_eq_add_neg]

private lemma relCommutatorLength_zpow_le {N : Subgroup G} [N.Normal]
    (u : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) (c : ℤ) :
    relCommutatorLength G N (u ^ c) ≤ c.natAbs * relCommutatorLength G N u := by
  have hnat : ∀ n : ℕ, relCommutatorLength G N (u ^ n) ≤ n * relCommutatorLength G N u := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Nat.succ_mul, Nat.add_comm]
      exact (relCommutatorLength_mul_le _ _).trans (Nat.add_le_add le_rfl ih)
  cases c with
  | ofNat n => simpa using hnat n
  | negSucc n => rw [zpow_negSucc, relCommutatorLength_inv]; exact hnat (n + 1)

private lemma stableRelCommutatorLength_le_of_odd_pow_bound {N : Subgroup G}
    {x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)} {M_den A B : ℕ} (hM : 0 < M_den)
    (hbound : ∀ m : ℕ, relCommutatorLength G N (x ^ (M_den * (2 * m + 1))) ≤ A * m + B) :
    stableRelCommutatorLength G N x ≤ (A : ℝ) / (2 * (M_den : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M_den : ℝ) := by positivity
  have htend : Tendsto (fun m : ℕ ↦ ((A : ℝ) * (m : ℝ) + (B : ℝ)) /
        ((M_den : ℝ) * (2 * (m : ℝ) + 1))) atTop (𝓝 ((A : ℝ) / (2 * (M_den : ℝ)))) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((A : ℝ) + (B : ℝ) / (m : ℝ)) /
          ((M_den : ℝ) * (2 + 1 / (m : ℝ)))) atTop
        (𝓝 (((A : ℝ) + 0) / ((M_den : ℝ) * (2 + 0)))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
        ((tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).const_mul (M_den : ℝ))
        (by positivity)
    rw [add_zero, add_zero, mul_comm (M_den : ℝ) 2] at h1
    exact h1.congr' ((eventually_ne_atTop 0).mono fun m hm ↦ by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm; field_simp [hm0, hM_pos.ne'])
  refine ge_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
  have hle : (relCommutatorLength G N (x ^ (M_den * (2 * m + 1))) : ℝ) ≤
      (A : ℝ) * (m : ℝ) + (B : ℝ) := by exact_mod_cast hbound m
  exact (stableRelCommutatorLength_le_div G N x (n := M_den * (2 * m + 1))
    (Nat.succ_le_of_lt (Nat.mul_pos hM (by omega)))).trans
    ((div_le_div_of_nonneg_right hle (by positivity)).trans_eq (by push_cast; ring))

private lemma relCommutatorLength_of_commutator_relCommutator {N : Subgroup G} [N.Normal]
    (u : _root_.commutator ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    relCommutatorLength G N u.1 ≤ commutatorLength u := by
  obtain ⟨L, hlen, hprod⟩ := IsRelCommutatorProduct.of_isCommutatorProduct_subgroup
    (N := ⁅(⊤ : Subgroup G), N⁆) (isCommutatorProduct_commutatorLength u)
  exact relCommutatorLength_le_of_isRelCommutatorProduct
    ⟨L.map fun p ↦ (p.1, ⟨p.2.1, relCommutator_le G N p.2.2⟩), by simp [hlen],
      by simpa [Function.comp_def] using hprod⟩

private lemma exists_relComm_of_relChainGenWord_list {N : Subgroup G} [N.Normal] (m : ℕ)
    (l : List (RelChainIdx N)) (z : RelChainIdx N → ℤ) :
    ∃ w : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G),
      relCommutatorLength G N w ≤
        (l.map fun i ↦ if i.isLeft then (z i).natAbs else 0).sum * (m + 1) +
          (l.map fun i ↦ match i with | Sum.inr (Sum.inr _) => (z i).natAbs | _ => 0).sum ∧
      FreeGroup.lift (fun x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) ↦ x ^ (2 * m + 1))
        (l.map fun i ↦ relChainGenWord i ^ z i).prod = w := by
  let P := 2 * m + 1
  let Γ := ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)
  let ev : FreeGroup Γ →* Γ := FreeGroup.lift fun x ↦ x ^ P
  have hsingle : ∀ i : RelChainIdx N, ∃ w : Γ,
      relCommutatorLength G N w ≤ (if i.isLeft then (z i).natAbs else 0) * (m + 1) +
        (match i with | Sum.inr (Sum.inr _) => (z i).natAbs | _ => 0) ∧
      ev (relChainGenWord i ^ z i) = w := fun i ↦ by
    rcases i with p | (⟨u, k⟩ | ⟨g, u⟩)
    · have hcol := mul_odd_pow_eq_oddPowCollect p.1 p.2 m
      rw [zpow_neg, zpow_natCast] at hcol
      let u_comm : _root_.commutator Γ := conjCommutator (p.1 ^ P)
        (commutatorElementSubgroup (p.2 ^ P) ((p.1 ^ m)⁻¹)) * (oddPowCollect p.1 p.2 m)⁻¹
      have hu_coe : ev (relChainGenWord (Sum.inl p)) = u_comm.1 := by
        simp only [ev, relChainGenWord, map_mul, map_inv, FreeGroup.lift_apply_of, u_comm,
          Subgroup.coe_mul, Subgroup.coe_inv, coe_conjCommutator, coe_commutatorElementSubgroup]
        rw [show P = 2 * m + 1 from rfl, hcol, commutatorElement_def]; group
      have hu_le : relCommutatorLength G N u_comm.1 ≤ m + 1 :=
        (relCommutatorLength_of_commutator_relCommutator u_comm).trans
          ((commutatorLength_mul_le _ _).trans (by
            rw [commutatorLength_conj, commutatorLength_inv, Nat.add_comm m 1]
            exact Nat.add_le_add (commutatorLength_commutatorElementSubgroup_le _ _)
              (commutatorLength_oddPowCollect_le _ _ m)))
      exact ⟨u_comm.1 ^ z (Sum.inl p),
        by simpa using (relCommutatorLength_zpow_le u_comm.1 _).trans (Nat.mul_le_mul_left _ hu_le),
        by rw [map_zpow, hu_coe]⟩
    · refine ⟨1, by simp, ?_⟩
      simp only [ev, relChainGenWord, map_zpow, map_mul, map_inv, FreeGroup.lift_apply_of,
        ← zpow_natCast]; group
    · let c : Γ := relCommutatorElement G N g ⟨(u ^ P : Γ).1, relCommutator_le G N (u ^ P).2⟩
      have hc_eq : ev (relChainGenWord (Sum.inr (Sum.inr (g, u)))) = c := Subtype.ext (by
        simp only [ev, relChainGenWord, map_mul, map_inv, FreeGroup.lift_apply_of]
        rw [← conjRelCommutator_pow]; dsimp only [Γ, c]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_conjRelCommutator, Subgroup.coe_pow,
          coe_relCommutatorElement, commutatorElement_def])
      refine ⟨c ^ z (Sum.inr (Sum.inr (g, u))), ?_, by rw [map_zpow, hc_eq]⟩
      simpa using (relCommutatorLength_zpow_le c _).trans
        (Nat.mul_le_mul_left _ (relCommutatorLength_relCommutatorElement_le_one G N g _))
  induction l with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons i l ih =>
    obtain ⟨w₁, hw₁_len, hw₁_eq⟩ := hsingle i; obtain ⟨w₂, hw₂_len, hw₂_eq⟩ := ih
    refine ⟨w₁ * w₂, ?_, by rw [List.map_cons, List.prod_cons, map_mul, hw₁_eq, hw₂_eq]⟩
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact (relCommutatorLength_mul_le w₁ w₂).trans
      ((Nat.add_le_add hw₁_len hw₂_len).trans_eq (by omega))

private lemma two_mul_stableRelCommutatorLength_le_relBarNorm {N : Subgroup G} [N.Normal]
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) (ξ : RelChainIdx N →₀ ℝ)
    (hξ : relChainLin ξ = Finsupp.single x 1) :
    2 * stableRelCommutatorLength G N x ≤ relBarNorm ξ := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hrel : ∀ y : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G),
      ∑ i ∈ ξ.support, ξ i * (relChainGenInt i y : ℝ) = Finsupp.single x (1 : ℤ) y := fun y ↦ by
    have hpt := DFunLike.congr_fun hξ y
    rw [relChainLin, Finsupp.linearCombination_apply, Finsupp.sum_apply] at hpt
    rw [cast_single_eq_rel, Int.cast_one, ← hpt]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [relChainGenReal]
  let w_ind : RelChainIdx N → ℝ := fun i ↦ if i.isLeft then 1 else 0
  obtain ⟨M_den, z, hM1, hT_le, hcoeff⟩ := exists_int_approx_rel
    relChainGenInt (Finsupp.single x 1) ξ hε w_ind (fun i ↦ by cases i <;> simp [w_ind]) hrel
  let l := ξ.support.toList
  let T : ℕ := (l.map fun i ↦ if i.isLeft then (z i).natAbs else 0).sum
  let K_conj : ℕ := (l.map fun i ↦ match i with | Sum.inr (Sum.inr _) => (z i).natAbs | _ => 0).sum
  have hT_eq : (T : ℝ) = ∑ i ∈ ξ.support, w_ind i * ((z i).natAbs : ℝ) := by
    rw [show T = ∑ i ∈ ξ.support, (if i.isLeft then (z i).natAbs else 0) by
      dsimp only [T, l]; rw [← Finset.sum_map_toList], Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by cases i <;> simp [w_ind]
  have hw_norm : ∑ i ∈ ξ.support, w_ind i * |ξ i| = relBarNorm ξ :=
    Finset.sum_congr rfl fun i _ ↦ by cases i <;> simp [w_ind]
  let Γ := ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)
  let W_tot : FreeGroup Γ :=
    (l.map fun i ↦ relChainGenWord i ^ z i).prod * (FreeGroup.of x ^ M_den)⁻¹
  have hW_mem : W_tot ∈ _root_.commutator (FreeGroup Γ) :=
    mem_commutator_freeGroup_of_wordAbRel (by
      rw [show Multiplicative.toAdd (wordAbRel W_tot) =
          Multiplicative.toAdd (wordAbRel (l.map fun i ↦ relChainGenWord i ^ z i).prod) -
            Multiplicative.toAdd (wordAbRel (FreeGroup.of x ^ M_den)) by
        simp [W_tot, sub_eq_add_neg], toAdd_wordAbRel_list_prod]
      have hlist_sum :
          (l.map fun i ↦ Multiplicative.toAdd (wordAbRel (relChainGenWord i ^ z i))).sum =
            ∑ i ∈ ξ.support, z i • relChainGenInt i := by
        dsimp only [l]; rw [Finset.sum_map_toList]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_zpow, toAdd_zpow, toAdd_wordAbRel_relChainGenWord]
      rw [hlist_sum, hcoeff, map_pow, toAdd_pow, wordAbRel, FreeGroup.lift_apply_of, toAdd_ofAdd]
      simp)
  let w_free : _root_.commutator (FreeGroup Γ) := ⟨W_tot, hW_mem⟩
  let C₀ : ℕ := T + K_conj + commutatorLength w_free
  have hcl_bound : ∀ m : ℕ, relCommutatorLength G N (x ^ (M_den * (2 * m + 1))) ≤ T * m + C₀ :=
    fun m ↦ by
      let P := 2 * m + 1
      let ev : FreeGroup Γ →* Γ := FreeGroup.lift fun y ↦ y ^ P
      obtain ⟨w_gen, hw_len, hw_eval⟩ := exists_relComm_of_relChainGenWord_list m l z
      have hev : ev (l.map fun i ↦ relChainGenWord i ^ z i).prod = w_gen := hw_eval
      have hfac_x : x ^ (M_den * P) = (mapCommutator ev w_free).1⁻¹ * w_gen := by
        simp only [coe_mapCommutator, w_free, W_tot, map_mul, map_inv, map_pow, hev, ev,
          FreeGroup.lift_apply_of, ← pow_mul, mul_comm M_den P]; group
      have hfree_le : relCommutatorLength G N (mapCommutator ev w_free).1⁻¹ ≤
          commutatorLength w_free := by
        rw [relCommutatorLength_inv]
        exact (relCommutatorLength_of_commutator_relCommutator _).trans
          (commutatorLength_mapCommutator_le ev w_free)
      have hsum_le := (relCommutatorLength_mul_le ((mapCommutator ev w_free).1⁻¹) w_gen).trans
        (Nat.add_le_add hfree_le hw_len)
      rw [hfac_x]; dsimp only [T, K_conj] at hw_len hsum_le ⊢; dsimp only [C₀]
      rw [Nat.mul_add, Nat.mul_one] at hsum_le; omega
  have hM_pos : 0 < (M_den : ℝ) := by positivity
  have h2scl_le : 2 * stableRelCommutatorLength G N x ≤ (T : ℝ) / (M_den : ℝ) :=
    (mul_le_mul_of_nonneg_left (stableRelCommutatorLength_le_of_odd_pow_bound hM1 hcl_bound)
      zero_le_two).trans_eq (by field_simp [hM_pos.ne'])
  exact h2scl_le.trans (by rw [div_le_iff₀ hM_pos, mul_comm, hT_eq, ← hw_norm]; exact hT_le)

/-- Hahn–Banach separation on `Γ = ⁅⊤, N⁆`: whenever `0 < stableRelCommutatorLength G N x`, there
exists `φ ∈ Q(⁅⊤, N⁆)^G` with `quasimorphismDefect φ ≤ 1` and
`φ x = 2 * stableRelCommutatorLength G N x`. -/
theorem exists_invHomogeneousQuasimorphism_of_pos {N : Subgroup G} [N.Normal]
    {x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)} (hpos : 0 < stableRelCommutatorLength G N x) :
    ∃ φ : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) → ℝ,
      IsHomogeneousQuasimorphism φ ∧ IsConjInvariant G ⁅(⊤ : Subgroup G), N⁆ φ ∧
        quasimorphismDefect φ ≤ 1 ∧ φ x = 2 * stableRelCommutatorLength G N x := by
  let Γ := ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)
  let v : ℝ := 2 * stableRelCommutatorLength G N x
  have hv_pos : 0 < v := by positivity
  let ex : Γ →₀ ℝ := Finsupp.single x 1
  let R_sub : Submodule ℝ (Γ →₀ ℝ) := LinearMap.range (relChainLin (G := G) (N := N))
  by_cases hx_mem : ex ∈ R_sub
  · let f₀ : (RelChainIdx N →₀ ℝ) →ₗ.[ℝ] ℝ :=
      { domain := Submodule.comap (relChainLin (G := G) (N := N)) (ℝ ∙ ex)
        toFun := (Finsupp.lapply x ∘ₗ (v • LinearMap.id)).comp
          ((relChainLin (G := G) (N := N)).comp (Submodule.subtype _)) }
    have hf₀_apply : ∀ (ξ) (h : ξ ∈ f₀.domain), f₀ ⟨ξ, h⟩ = v * relChainLin ξ x := fun _ _ ↦ rfl
    have hf₀_le : ∀ p : f₀.domain, f₀ p ≤ relBarNorm p.1 := by
      rintro ⟨ξ, hξ⟩; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hξ
      rw [hf₀_apply, show v * relChainLin ξ x = c * v by rw [← hc]; simp [ex, mul_comm]]
      rcases lt_or_ge 0 c with hc_pos | hc_nonpos
      · have h2 := two_mul_stableRelCommutatorLength_le_relBarNorm x (c⁻¹ • ξ)
          (by rw [map_smul, ← hc, inv_smul_smul₀ hc_pos.ne'])
        rw [relBarNorm_smul, abs_of_pos (inv_pos.mpr hc_pos)] at h2
        exact (mul_le_mul_of_nonneg_left h2 hc_pos.le).trans_eq (mul_inv_cancel_left₀ hc_pos.ne' _)
      · exact (mul_nonpos_of_nonpos_of_nonneg hc_nonpos hv_pos.le).trans (relBarNorm_nonneg ξ)
    obtain ⟨Λ, hΛ_eq, hΛ_le⟩ := exists_extension_of_le_sublinear f₀ relBarNorm
      (fun c hc ξ ↦ (relBarNorm_smul c ξ).trans (by rw [abs_of_pos hc])) relBarNorm_add_le hf₀_le
    have hker : ∀ ξ, relChainLin ξ = 0 → Λ ξ = 0 := fun ξ h0 ↦ by
      have hdom : ξ ∈ f₀.domain := Submodule.mem_comap.mpr (h0.symm ▸ Submodule.zero_mem _)
      rw [hΛ_eq ⟨ξ, hdom⟩, hf₀_apply, h0]; simp
    let Λ_range : R_sub →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ Λ w.2.choose
        map_add' := fun a b ↦ by
          have hz : relChainLin ((a + b).2.choose - (a.2.choose + b.2.choose)) = 0 := by
            rw [map_sub, map_add, (a + b).2.choose_spec, a.2.choose_spec, b.2.choose_spec,
              Submodule.coe_add, sub_self]
          linarith [hker _ hz, map_sub Λ (a + b).2.choose (a.2.choose + b.2.choose),
            map_add Λ a.2.choose b.2.choose]
        map_smul' := fun c a ↦ by
          have hz : relChainLin ((c • a).2.choose - c • a.2.choose) = 0 := by
            rw [map_sub, map_smul, (c • a).2.choose_spec, a.2.choose_spec, SetLike.val_smul,
              sub_self]
          have hsm := map_smul Λ c a.2.choose; rw [smul_eq_mul] at hsm
          simp only [RingHom.id_apply, smul_eq_mul]
          linarith [hker _ hz, map_sub Λ (c • a).2.choose (c • a.2.choose), hsm] }
    obtain ⟨Λ_ext, hΛ_ext⟩ := Λ_range.exists_extend
    have heval_chain : ∀ ξ, Λ_ext (relChainLin ξ) = Λ ξ := fun ξ ↦ by
      let w : R_sub := ⟨relChainLin ξ, ⟨ξ, rfl⟩⟩
      have h1 : Λ_ext (relChainLin ξ) = Λ w.2.choose := DFunLike.congr_fun hΛ_ext w
      have h2 : relChainLin (w.2.choose - ξ) = 0 := by rw [map_sub, w.2.choose_spec, sub_self]
      linarith [h1, hker _ h2, map_sub Λ w.2.choose ξ]
    have hΛ_abs : ∀ ξ, |Λ ξ| ≤ relBarNorm ξ := fun ξ ↦
      abs_le.mpr ⟨by have h := hΛ_le (-ξ); rw [map_neg, relBarNorm_neg] at h; linarith, hΛ_le ξ⟩
    let φ : Γ → ℝ := fun u ↦ Λ_ext (Finsupp.single u 1)
    have hqm1 : IsQuasimorphismWith 1 φ := ⟨zero_le_one, fun a b ↦ by
      let ξab : RelChainIdx N →₀ ℝ := Finsupp.single (Sum.inl (a, b)) 1
      have hb : |Λ ξab| ≤ 1 := (hΛ_abs ξab).trans_eq (by simp [ξab, relBarNorm_single])
      rw [← heval_chain ξab, show relChainLin ξab = relChainGenReal (Sum.inl (a, b)) by
        simp [ξab, relChainLin], relChainGenReal_inl, map_add, map_sub] at hb; dsimp only [φ]
      rwa [show |Λ_ext (Finsupp.single (a * b) 1) - Λ_ext (Finsupp.single a 1) -
          Λ_ext (Finsupp.single b 1)| = |Λ_ext (Finsupp.single b 1) -
          Λ_ext (Finsupp.single (a * b) 1) + Λ_ext (Finsupp.single a 1)| by
        rw [← abs_neg]; congr 1; ring]⟩
    have hhomog : IsPowerHomogeneous φ := isPowerHomogeneous_iff.mpr fun u k ↦ by
      let ξuk : RelChainIdx N →₀ ℝ := Finsupp.single (Sum.inr (Sum.inl (u, k))) 1
      have hb : Λ ξuk = 0 :=
        abs_nonpos_iff.mp ((hΛ_abs ξuk).trans_eq (by simp [ξuk, relBarNorm_single]))
      rw [← heval_chain ξuk, show relChainLin ξuk = relChainGenReal (Sum.inr (Sum.inl (u, k))) by
        simp [ξuk, relChainLin], relChainGenReal_pow, map_sub, map_smul, smul_eq_mul] at hb
      dsimp only [φ]; linarith
    have hinv : IsConjInvariant G ⁅(⊤ : Subgroup G), N⁆ φ := isConjInvariant_iff.mpr fun g u ↦ by
      let ξgu : RelChainIdx N →₀ ℝ := Finsupp.single (Sum.inr (Sum.inr (g, u))) 1
      have hb : Λ ξgu = 0 :=
        abs_nonpos_iff.mp ((hΛ_abs ξgu).trans_eq (by simp [ξgu, relBarNorm_single]))
      rw [← heval_chain ξgu, show relChainLin ξgu = relChainGenReal (Sum.inr (Sum.inr (g, u))) by
        simp [ξgu, relChainLin], relChainGenReal_conj, map_sub] at hb
      dsimp only [φ, conjRelCommutator] at hb ⊢; linarith
    obtain ⟨ξ₀, hξ₀⟩ := hx_mem
    have hdom : ξ₀ ∈ f₀.domain :=
      Submodule.mem_comap.mpr (hξ₀.symm ▸ Submodule.mem_span_singleton_self ex)
    have hφx : φ x = v := by
      change Λ_ext ex = v; rw [← hξ₀, heval_chain, hΛ_eq ⟨ξ₀, hdom⟩, hf₀_apply, hξ₀]; simp [ex]
    exact ⟨φ, ⟨hqm1.isQuasimorphism, hhomog⟩, hinv,
      (hqm1.isQuasimorphism.quasimorphismDefect_le_iff zero_le_one).mpr hqm1, hφx⟩
  · let qMap := R_sub.mkQ
    have hqx_ne : qMap ex ≠ 0 := by rwa [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hex_coeff : ∀ z : (ℝ ∙ qMap ex), ∃ r : ℝ, r • qMap ex = z.1 :=
      fun z ↦ Submodule.mem_span_singleton.mp z.2
    let f₀ : (ℝ ∙ qMap ex) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ (hex_coeff z).choose * v
        map_add' := fun z₁ z₂ ↦ by
          have heq : ((hex_coeff z₁).choose + (hex_coeff z₂).choose -
              (hex_coeff (z₁ + z₂)).choose) • qMap ex = 0 := by
            rw [sub_smul, add_smul, (hex_coeff z₁).choose_spec, (hex_coeff z₂).choose_spec,
              (hex_coeff (z₁ + z₂)).choose_spec]; exact sub_self (z₁.1 + z₂.1)
          nlinarith [(smul_eq_zero.mp heq).resolve_right hqx_ne]
        map_smul' := fun r z ↦ by
          have heq : (r * (hex_coeff z).choose - (hex_coeff (r • z)).choose) • qMap ex = 0 := by
            rw [sub_smul, mul_smul, (hex_coeff z).choose_spec, (hex_coeff (r • z)).choose_spec]
            exact sub_self (r • z.1)
          simp only [RingHom.id_apply, smul_eq_mul]
          nlinarith [(smul_eq_zero.mp heq).resolve_right hqx_ne] }
    obtain ⟨ψ_quot, hψ_quot⟩ := f₀.exists_extend
    let Λ_ext : (Γ →₀ ℝ) →ₗ[ℝ] ℝ := ψ_quot.comp qMap
    have hΛ_ker : ∀ i, Λ_ext (relChainGenReal i) = 0 := fun i ↦ by
      have hmk : qMap (relChainGenReal i) = 0 :=
        (Submodule.Quotient.mk_eq_zero R_sub).mpr ⟨Finsupp.single i 1, by simp [relChainLin]⟩
      simp [Λ_ext, hmk]
    let φ : Γ → ℝ := fun u ↦ Λ_ext (Finsupp.single u 1)
    have hhom : ∀ a b : Γ, φ (a * b) = φ a + φ b := fun a b ↦ by
      have h0 := hΛ_ker (Sum.inl (a, b))
      rw [relChainGenReal_inl, map_add, map_sub] at h0; dsimp only [φ]; linarith
    have hqm0 : IsQuasimorphismWith 0 φ := isQuasimorphismWith_zero_iff.mpr hhom
    have hhomog : IsPowerHomogeneous φ := isPowerHomogeneous_iff.mpr fun u k ↦ by
      have h0 := hΛ_ker (Sum.inr (Sum.inl (u, k)))
      rw [relChainGenReal_pow, map_sub, map_smul, smul_eq_mul] at h0; dsimp only [φ]; linarith
    have hinv : IsConjInvariant G ⁅(⊤ : Subgroup G), N⁆ φ := isConjInvariant_iff.mpr fun g u ↦ by
      have h0 := hΛ_ker (Sum.inr (Sum.inr (g, u)))
      rw [relChainGenReal_conj, map_sub] at h0; dsimp only [φ, conjRelCommutator] at h0 ⊢; linarith
    have hφx : φ x = v := by
      let z₀ : (ℝ ∙ qMap ex) := ⟨qMap ex, Submodule.mem_span_singleton_self _⟩
      have h1 : ψ_quot z₀ = f₀ z₀ := DFunLike.congr_fun hψ_quot z₀
      have hspec : (hex_coeff z₀).choose • qMap ex = (1 : ℝ) • qMap ex := by
        rw [one_smul]; exact (hex_coeff z₀).choose_spec
      have hc1 : (hex_coeff z₀).choose = 1 :=
        sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hspec, sub_self])).resolve_right hqx_ne)
      change ψ_quot z₀ = v; rw [h1]; change (hex_coeff z₀).choose * v = v; rw [hc1, one_mul]
    exact ⟨φ, ⟨hqm0.isQuasimorphism, hhomog⟩, hinv,
      (hqm0.isQuasimorphism.quasimorphismDefect_eq_zero_iff.mpr hhom).le.trans zero_le_one, hφx⟩

/-- Unconditional vanishing criterion on `Γ = ⁅⊤, N⁆`: if every `G`-conjugation-invariant
homogeneous quasimorphism on `⁅⊤, N⁆` vanishes at `x`, then
`stableRelCommutatorLength G N x = 0`. -/
theorem stableRelCommutatorLength_eq_zero_of_forall_invHomogeneousQuasimorphism_eq_zero
    {N : Subgroup G} [N.Normal] {x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)}
    (hzero : ∀ φ ∈ invHomogeneousQuasimorphismSubmodule G ⁅(⊤ : Subgroup G), N⁆, φ x = 0) :
    stableRelCommutatorLength G N x = 0 := by
  by_contra hne
  have hpos : 0 < stableRelCommutatorLength G N x :=
    lt_of_le_of_ne (stableRelCommutatorLength_nonneg G N x) (Ne.symm hne)
  obtain ⟨φ, hφ, hinv, -, hval⟩ := exists_invHomogeneousQuasimorphism_of_pos hpos
  linarith [hzero φ ⟨hφ, hinv⟩]

/-- Unconditional extended-real upper bound on `Γ = ⁅⊤, N⁆`: for every normal subgroup `N ⊴ G` and
`x ∈ ⁅⊤, N⁆` (without assuming `⁅⊤, N⁆ = N`), `ENNReal.ofReal (stableRelCommutatorLength G N x)` is
at most the supremum over `φ ∈ Q(⁅⊤, N⁆)^G` of
`ENNReal.ofReal |φ x| / ENNReal.ofReal (2 * quasimorphismDefect φ)`. -/
theorem stableRelCommutatorLength_le_sSup_defect_pos_ennreal {N : Subgroup G} [N.Normal]
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    ENNReal.ofReal (stableRelCommutatorLength G N x) ≤
      sSup ((fun φ : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) → ℝ ↦
          ENNReal.ofReal |φ x| / ENNReal.ofReal (2 * quasimorphismDefect φ)) ''
        (invHomogeneousQuasimorphismSubmodule G ⁅(⊤ : Subgroup G), N⁆ : Set _)) := by
  rcases eq_or_lt_of_le (stableRelCommutatorLength_nonneg G N x) with h0 | hpos
  · simp [← h0]
  · obtain ⟨φ, hφ, hinv, hD_le, hval⟩ := exists_invHomogeneousQuasimorphism_of_pos hpos
    refine le_trans ?_ (le_sSup ⟨φ, ⟨hφ, hinv⟩, rfl⟩)
    dsimp only; rw [hval, abs_of_pos (by positivity)]
    rcases eq_or_lt_of_le (quasimorphismDefect_nonneg φ) with hD0 | hDpos
    · rw [← hD0, mul_zero, ENNReal.ofReal_zero,
        ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
    · rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mpr (by nlinarith))

/-- Extremal attainment in `G`-invariant Bavard duality on `N` when `⁅⊤, N⁆ = N`: whenever
`0 < stableRelCommutatorLength G N x`, there exists `φ ∈ Q(N)^G` with `quasimorphismDefect φ = 1`
and `φ x = 2 * stableRelCommutatorLength G N x`. -/
theorem exists_extremal_invHomogeneousQuasimorphism_of_pos {N : Subgroup G} [N.Normal]
    (hN : ⁅(⊤ : Subgroup G), N⁆ = N) {x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)}
    (hpos : 0 < stableRelCommutatorLength G N x) :
    ∃ φ : N → ℝ, IsHomogeneousQuasimorphism φ ∧ IsConjInvariant G N φ ∧
      quasimorphismDefect φ = 1 ∧
      φ ⟨x.1, relCommutator_le G N x.2⟩ = 2 * stableRelCommutatorLength G N x := by
  obtain ⟨ψ, hψ, hinvψ, hDψ_le, hvalψ⟩ := exists_invHomogeneousQuasimorphism_of_pos hpos
  let e : N ≃* ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) := (MulEquiv.subgroupCongr hN).symm
  let φ : N → ℝ := ψ ∘ e.toMonoidHom
  have hφ : IsHomogeneousQuasimorphism φ := hψ.comp_monoidHom e.toMonoidHom
  have hinv : IsConjInvariant G N φ := isConjInvariant_iff.mpr fun g y ↦
    (congrArg ψ (Subtype.ext rfl)).trans (hinvψ g (e y))
  have hD_eq : quasimorphismDefect φ = quasimorphismDefect ψ :=
    quasimorphismDefect_comp_monoidHom_eq_of_surjective e.toMonoidHom e.surjective
  have hφx : φ ⟨x.1, relCommutator_le G N x.2⟩ = 2 * stableRelCommutatorLength G N x := by
    dsimp only [φ, Function.comp_apply]
    rw [show e.toMonoidHom ⟨x.1, relCommutator_le G N x.2⟩ = x from Subtype.ext rfl, hvalψ]
  have hb := hφ.abs_map_le_two_mul_stableRelCommutatorLength hinv x
  rw [hφx, abs_of_pos (by positivity)] at hb
  exact ⟨φ, hφ, hinv, le_antisymm (hD_eq.trans_le hDψ_le) (by nlinarith), hφx⟩

/-- Extremal attainment directly on `Γ = ⁅⊤, N⁆` when `⁅⊤, N⁆ = N`. -/
theorem exists_extremal_invHomogeneousQuasimorphism_relCommutator_of_pos {N : Subgroup G}
    [N.Normal] (hN : ⁅(⊤ : Subgroup G), N⁆ = N) {x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)}
    (hpos : 0 < stableRelCommutatorLength G N x) :
    ∃ ψ : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) → ℝ,
      IsHomogeneousQuasimorphism ψ ∧ IsConjInvariant G ⁅(⊤ : Subgroup G), N⁆ ψ ∧
        quasimorphismDefect ψ = 1 ∧ ψ x = 2 * stableRelCommutatorLength G N x := by
  obtain ⟨φ, hφ, hinv, hD1, hφx⟩ := exists_extremal_invHomogeneousQuasimorphism_of_pos hN hpos
  let e : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G) ≃* N := MulEquiv.subgroupCongr hN
  refine ⟨φ ∘ e.toMonoidHom, hφ.comp_monoidHom e.toMonoidHom,
    isConjInvariant_iff.mpr fun g u ↦ (congrArg φ (Subtype.ext rfl)).trans (hinv g (e u)),
    (quasimorphismDefect_comp_monoidHom_eq_of_surjective e.toMonoidHom e.surjective).trans hD1, ?_⟩
  dsimp only [Function.comp_apply]
  exact (congrArg φ (Subtype.ext rfl)).trans hφx

private lemma zero_mem_invHQM_defect_le_one (N : Subgroup G) [N.Normal] :
    (0 : N → ℝ) ∈
      {φ | IsHomogeneousQuasimorphism φ ∧ IsConjInvariant G N φ ∧ quasimorphismDefect φ ≤ 1} :=
  ⟨(invHomogeneousQuasimorphismSubmodule G N).zero_mem.1,
    (invHomogeneousQuasimorphismSubmodule G N).zero_mem.2,
    ((quasimorphismSubmodule N).zero_mem.quasimorphismDefect_eq_zero_iff.mpr
      fun _ _ ↦ by simp).le.trans zero_le_one⟩

/-- Upper bound in `G`-invariant Bavard duality: when `⁅⊤, N⁆ = N`,
`stableRelCommutatorLength G N x` is bounded above by
`sup_{φ ∈ Q(N)^G, D(φ) > 0} |φ(x)| / (2 D(φ))`. -/
theorem stableRelCommutatorLength_le_sSup_defect_pos {N : Subgroup G} [N.Normal]
    (hN : ⁅(⊤ : Subgroup G), N⁆ = N) (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    stableRelCommutatorLength G N x ≤
      sSup ((fun φ : N → ℝ ↦
          |φ ⟨x.1, relCommutator_le G N x.2⟩| / (2 * quasimorphismDefect φ)) ''
        {φ | IsHomogeneousQuasimorphism φ ∧ IsConjInvariant G N φ ∧
          0 < quasimorphismDefect φ}) := by
  let S := (fun φ : N → ℝ ↦
      |φ ⟨x.1, relCommutator_le G N x.2⟩| / (2 * quasimorphismDefect φ)) ''
    {φ | IsHomogeneousQuasimorphism φ ∧ IsConjInvariant G N φ ∧ 0 < quasimorphismDefect φ}
  change stableRelCommutatorLength G N x ≤ sSup S
  have hbdd : BddAbove S := ⟨stableRelCommutatorLength G N x, by
    rintro _ ⟨φ, ⟨hφ, hinv, hD⟩, rfl⟩
    exact hφ.div_two_mul_defect_le_stableRelCommutatorLength hinv hD x⟩
  rcases eq_or_lt_of_le (stableRelCommutatorLength_nonneg G N x) with h0 | hpos
  · rcases S.eq_empty_or_nonempty with hemp | ⟨_, ⟨φ, ⟨hφ, hinv, hD⟩, rfl⟩⟩
    · rw [← h0, hemp, Real.sSup_empty]
    · rw [← h0]; exact (show 0 ≤ |φ ⟨x.1, relCommutator_le G N x.2⟩| / (2 * quasimorphismDefect φ)
        by positivity).trans (le_csSup hbdd ⟨φ, ⟨hφ, hinv, hD⟩, rfl⟩)
  · obtain ⟨φ, hφ, hinv, hD1, hval⟩ := exists_extremal_invHomogeneousQuasimorphism_of_pos hN hpos
    refine (le_csSup hbdd ⟨φ, ⟨hφ, hinv, by linarith⟩, rfl⟩).trans' (le_of_eq ?_)
    dsimp only; rw [hval, abs_of_pos (by positivity), hD1]; ring

/-- **Kawasaki–Kimura `G`-invariant Bavard duality theorem** (defect-normalized form): assuming
`⁅⊤, N⁆ = N` (in particular, whenever `N` is perfect), for every `x ∈ ⁅⊤, N⁆`,
`scl_{G,N}(x) = sup_{φ ∈ Q(N)^G, D(φ) > 0} |φ(x)| / (2 D(φ))`. -/
theorem stableRelCommutatorLength_eq_sSup_defect_pos {N : Subgroup G} [N.Normal]
    (hN : ⁅(⊤ : Subgroup G), N⁆ = N) (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    stableRelCommutatorLength G N x =
      sSup ((fun φ : N → ℝ ↦
          |φ ⟨x.1, relCommutator_le G N x.2⟩| / (2 * quasimorphismDefect φ)) ''
        {φ | IsHomogeneousQuasimorphism φ ∧ IsConjInvariant G N φ ∧
          0 < quasimorphismDefect φ}) := by
  let S := (fun φ : N → ℝ ↦
      |φ ⟨x.1, relCommutator_le G N x.2⟩| / (2 * quasimorphismDefect φ)) ''
    {φ | IsHomogeneousQuasimorphism φ ∧ IsConjInvariant G N φ ∧ 0 < quasimorphismDefect φ}
  refine le_antisymm (stableRelCommutatorLength_le_sSup_defect_pos hN x) ?_
  change sSup S ≤ stableRelCommutatorLength G N x
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]; exact stableRelCommutatorLength_nonneg G N x
  · refine csSup_le hne ?_
    rintro _ ⟨φ, ⟨hφ, hinv, hD⟩, rfl⟩
    exact hφ.div_two_mul_defect_le_stableRelCommutatorLength hinv hD x

/-- **Kawasaki–Kimura `G`-invariant Bavard duality theorem** (unit-defect ball form): assuming
`⁅⊤, N⁆ = N`, for every `x ∈ ⁅⊤, N⁆`,
`scl_{G,N}(x) = (1 / 2) * sup_{φ ∈ Q(N)^G, D(φ) ≤ 1} |φ(x)|`. -/
theorem stableRelCommutatorLength_eq_half_sSup_defect_le_one {N : Subgroup G} [N.Normal]
    (hN : ⁅(⊤ : Subgroup G), N⁆ = N) (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    stableRelCommutatorLength G N x =
      (1 / 2 : ℝ) * sSup ((fun φ : N → ℝ ↦ |φ ⟨x.1, relCommutator_le G N x.2⟩|) ''
        {φ | IsHomogeneousQuasimorphism φ ∧ IsConjInvariant G N φ ∧
          quasimorphismDefect φ ≤ 1}) := by
  let S := (fun φ : N → ℝ ↦ |φ ⟨x.1, relCommutator_le G N x.2⟩|) ''
    {φ | IsHomogeneousQuasimorphism φ ∧ IsConjInvariant G N φ ∧ quasimorphismDefect φ ≤ 1}
  change stableRelCommutatorLength G N x = (1 / 2 : ℝ) * sSup S
  have hne : S.Nonempty := ⟨0, 0, zero_mem_invHQM_defect_le_one N, by simp⟩
  have hup : ∀ r ∈ S, r ≤ 2 * stableRelCommutatorLength G N x := by
    rintro _ ⟨ψ, ⟨hψ, hinv, hD⟩, rfl⟩
    exact (hψ.abs_map_le_two_mul_stableRelCommutatorLength hinv x).trans
      ((mul_le_mul_of_nonneg_right (c := 2 * 1) (by linarith)
        (stableRelCommutatorLength_nonneg G N x)).trans_eq (by ring))
  have hbdd : BddAbove S := ⟨2 * stableRelCommutatorLength G N x, hup⟩
  rcases eq_or_lt_of_le (stableRelCommutatorLength_nonneg G N x) with h0 | hpos
  · have hs0 : sSup S = 0 := le_antisymm ((csSup_le hne hup).trans_eq (by rw [← h0, mul_zero]))
      (le_csSup hbdd ⟨0, zero_mem_invHQM_defect_le_one N, by simp⟩)
    rw [← h0, hs0, mul_zero]
  · obtain ⟨φ, hφ, hinv, hD1, hval⟩ := exists_extremal_invHomogeneousQuasimorphism_of_pos hN hpos
    have hs : sSup S = 2 * stableRelCommutatorLength G N x := le_antisymm (csSup_le hne hup)
      (le_csSup hbdd ⟨φ, ⟨hφ, hinv, hD1.le⟩, by dsimp only; rw [hval, abs_of_pos (by positivity)]⟩)
    rw [hs]; ring

end RelativeBavardDuality

/-! ### Section extension and comparison with ordinary stable commutator length -/

section SectionExtension
variable {G : Type*} [Group G]

/-- Extension of `G`-invariant homogeneous quasimorphisms along a section homomorphism: if `N ⊴ G`,
`s : G ⧸ N →* G` satisfies `(QuotientGroup.mk' N).comp s = MonoidHom.id (G ⧸ N)`, and `φ ∈ Q(N)^G`,
then there exists a homogeneous quasimorphism `φHat : G → ℝ` extending `φ` with
`quasimorphismDefect φHat ≤ 2 * quasimorphismDefect φ`. -/
theorem exists_extend_homogeneousQuasimorphism_of_section {N : Subgroup G} [N.Normal]
    (s : G ⧸ N →* G) (hs : (QuotientGroup.mk' N).comp s = MonoidHom.id (G ⧸ N))
    {φ : N → ℝ} (hφ : IsHomogeneousQuasimorphism φ) (hinv : IsConjInvariant G N φ) :
    ∃ φHat : G → ℝ, IsHomogeneousQuasimorphism φHat ∧
      (∀ x : N, φHat (x : G) = φ x) ∧ quasimorphismDefect φHat ≤ 2 * quasimorphismDefect φ := by
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  let q : G →* G := s.comp π
  have hmem : ∀ g : G, (q g)⁻¹ * g ∈ N := fun g ↦ by
    rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv,
      show π (q g) = π g from DFunLike.congr_fun hs (π g), inv_mul_cancel]
  let φ' : G → ℝ := fun g ↦ φ ⟨(q g)⁻¹ * g, hmem g⟩
  have hqm' : IsQuasimorphismWith (quasimorphismDefect φ) φ' :=
    ⟨quasimorphismDefect_nonneg φ, fun g₁ g₂ ↦ by
      let u₁ : N := ⟨(q g₁)⁻¹ * g₁, hmem g₁⟩; let u₂ : N := ⟨(q g₂)⁻¹ * g₂, hmem g₂⟩
      let c₂ : N := ⟨q g₂ * (u₂ : G) * (q g₂)⁻¹, ‹N.Normal›.conj_mem u₂.1 u₂.2 (q g₂)⟩
      have hprod_conj : ⟨(q (g₁ * g₂))⁻¹ * (g₁ * g₂), hmem (g₁ * g₂)⟩ =
          (⟨(q g₂)⁻¹ * ((u₁ * c₂ : N) : G) * ((q g₂)⁻¹)⁻¹,
            ‹N.Normal›.conj_mem (u₁ * c₂).1 (u₁ * c₂).2 (q g₂)⁻¹⟩ : N) := by
        ext; simp only [map_mul, Subgroup.coe_mul, u₁, c₂, u₂]; group
      have hφ'_prod : φ' (g₁ * g₂) = φ (u₁ * c₂) := by
        dsimp only [φ']; rw [hprod_conj, hinv (q g₂)⁻¹ (u₁ * c₂)]
      change |φ' (g₁ * g₂) - φ u₁ - φ u₂| ≤ quasimorphismDefect φ
      rw [hφ'_prod, ← hinv (q g₂) u₂]; exact hφ.1.abs_map_mul_sub_le u₁ c₂⟩
  let φHat : G → ℝ := homogenizeQuasimorphism φ'
  have hD' : quasimorphismDefect φ' ≤ quasimorphismDefect φ :=
    (hqm'.isQuasimorphism.quasimorphismDefect_le_iff (quasimorphismDefect_nonneg φ)).mpr hqm'
  have hext' : ∀ x : N, φ' (x : G) = φ x := fun x ↦ by
    have hπx : π (x : G) = 1 := MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' N).symm ▸ x.2)
    have hqx : q (x : G) = 1 := by simp only [q, MonoidHom.comp_apply, hπx, map_one]
    dsimp only [φ']; congr 1; ext; simp [hqx]
  refine ⟨φHat, hqm'.isQuasimorphism.isHomogeneousQuasimorphism_homogenizeQuasimorphism,
    fun x ↦ ?_, (quasimorphismDefect_homogenizeQuasimorphism_le φ').trans
      (mul_le_mul_of_nonneg_left hD' zero_le_two)⟩
  refine tendsto_nhds_unique (hqm'.isQuasimorphism.tendsto_homogenizeQuasimorphism (x : G))
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_))
  dsimp only
  rw [← Subgroup.coe_pow N x n, hext' (x ^ n), hφ.2.map_pow x n,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Two-sided equivalence of `scl_G` and `scl_{G,N}` under a section homomorphism: if `N ⊴ G`
satisfies `⁅⊤, N⁆ = N` and `G → G ⧸ N` admits a homomorphic section `s : G ⧸ N →* G`, then for every
`x ∈ ⁅⊤, N⁆`, `scl_G(x) ≤ scl_{G,N}(x) ≤ 2 * scl_G(x)`. -/
theorem stableCommutatorLength_le_stableRelCommutatorLength_and_le_two_mul
    {N : Subgroup G} [N.Normal] (hN : ⁅(⊤ : Subgroup G), N⁆ = N)
    (s : G ⧸ N →* G) (hs : (QuotientGroup.mk' N).comp s = MonoidHom.id (G ⧸ N))
    (x : ↥(⁅(⊤ : Subgroup G), N⁆ : Subgroup G)) :
    stableCommutatorLength ⟨x.1, relCommutator_le_commutator G N x.2⟩ ≤
        stableRelCommutatorLength G N x ∧
      stableRelCommutatorLength G N x ≤
        2 * stableCommutatorLength ⟨x.1, relCommutator_le_commutator G N x.2⟩ := by
  let xG : _root_.commutator G := ⟨x.1, relCommutator_le_commutator G N x.2⟩
  refine ⟨stableCommutatorLength_le_stableRelCommutatorLength x, ?_⟩
  rw [stableRelCommutatorLength_eq_half_sSup_defect_le_one hN x]
  let S := (fun φ : N → ℝ ↦ |φ ⟨x.1, relCommutator_le G N x.2⟩|) ''
    {φ | IsHomogeneousQuasimorphism φ ∧ IsConjInvariant G N φ ∧ quasimorphismDefect φ ≤ 1}
  have hbound : sSup S ≤ 4 * stableCommutatorLength xG := by
    refine csSup_le ⟨0, 0, zero_mem_invHQM_defect_le_one N, by simp⟩ ?_
    rintro _ ⟨φ, ⟨hφ, hinv, hD⟩, rfl⟩
    obtain ⟨φHat, hφHat, hext, hDHat⟩ :=
      exists_extend_homogeneousQuasimorphism_of_section s hs hφ hinv
    dsimp only; rw [← hext ⟨x.1, relCommutator_le G N x.2⟩]
    exact (hφHat.abs_map_le_two_mul_stableCommutatorLength xG).trans
      ((mul_le_mul_of_nonneg_right (c := 2 * 2) (by linarith)
        (stableCommutatorLength_nonneg xG)).trans_eq (by ring))
  linarith

end SectionExtension

/-! ### Domain-authentic `[Nontrivial]` separation and non-vacuity witnesses -/

section SeparationWitnesses

/-- Positive and negative `[Nontrivial]` witnesses for `Group.IsConjInvariant`:
(1) on `Multiplicative ℤ` (`N = ⊤`), `x ↦ toAdd x` is a nonzero `G`-conjugation-invariant
homogeneous quasimorphism; (2) on `Equiv.Perm (Fin 3)` with `N = commutator (Equiv.Perm (Fin 3))`,
the indicator of a `3`-cycle is not `Equiv.Perm (Fin 3)`-conjugation-invariant. -/
theorem exists_nontrivial_isConjInvariant_witnesses :
    (Nontrivial ↥(⊤ : Subgroup (Multiplicative ℤ)) ∧
      ∃ φ : ↥(⊤ : Subgroup (Multiplicative ℤ)) → ℝ,
        IsHomogeneousQuasimorphism φ ∧ IsConjInvariant (Multiplicative ℤ) ⊤ φ ∧ φ ≠ 0) ∧
    (Nontrivial ↥(_root_.commutator (Equiv.Perm (Fin 3))) ∧
      ∃ f : ↥(_root_.commutator (Equiv.Perm (Fin 3))) → ℝ,
        ¬ IsConjInvariant (Equiv.Perm (Fin 3)) (_root_.commutator (Equiv.Perm (Fin 3))) f) := by
  refine ⟨⟨⟨⟨⟨Multiplicative.ofAdd 1, trivial⟩, ⟨Multiplicative.ofAdd 0, trivial⟩, fun h ↦ by
      have h1 := congrArg (Multiplicative.toAdd ∘ Subtype.val) h; simp at h1⟩⟩,
    fun x ↦ ((Multiplicative.toAdd x.1 : ℤ) : ℝ),
    ⟨⟨0, le_rfl, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩,
    isConjInvariant_iff.mpr fun _ _ ↦ by simp,
    fun h0 ↦ by have h1 := congrFun h0 ⟨Multiplicative.ofAdd 1, trivial⟩; simp at h1⟩, ?_⟩
  classical
  let s₀₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let s₁₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let γ : ↥(_root_.commutator (Equiv.Perm (Fin 3))) := commutatorElementSubgroup s₀₁ s₁₂
  have hγ_ne_one : γ ≠ 1 := fun h ↦ by
    have h0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0
    revert h0; dsimp [γ, s₀₁, s₁₂]; decide
  refine ⟨⟨⟨γ, 1, hγ_ne_one⟩⟩, fun x ↦ if x = γ then 1 else 0, fun hinv ↦ ?_⟩
  have hconj := hinv s₀₁ γ
  have hne : (⟨s₀₁ * (γ : Equiv.Perm (Fin 3)) * s₀₁⁻¹,
      (instNormalCommutator _).conj_mem γ.1 γ.2 s₀₁⟩ :
      ↥(_root_.commutator (Equiv.Perm (Fin 3)))) ≠ γ := fun h ↦ by
    have h0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) 0
    revert h0; dsimp [γ, s₀₁, s₁₂]; decide
  simp only [hne, ↓reduceIte] at hconj; norm_num at hconj

/-- Domain-authentic `[Nontrivial]` separation witnesses for `Group.stableRelCommutatorLength`:
on `FreeGroup Bool` (`N = ⊤`), `[of true, of false]` has `relCommutatorLength = 1` and
`stableRelCommutatorLength = 1 / 2`, while on `Equiv.Perm (Fin 3)` (`N = ⊤`),
`[swap 0 1, swap 1 2]` has `relCommutatorLength = 1` and `stableRelCommutatorLength = 0`. -/
theorem exists_nontrivial_stableRelCommutatorLength_witnesses :
    (Nontrivial ↥(⁅(⊤ : Subgroup (FreeGroup Bool)), (⊤ : Subgroup (FreeGroup Bool))⁆ :
        Subgroup (FreeGroup Bool)) ∧
      ∃ x : ↥(⁅(⊤ : Subgroup (FreeGroup Bool)), (⊤ : Subgroup (FreeGroup Bool))⁆ :
          Subgroup (FreeGroup Bool)),
        relCommutatorLength (FreeGroup Bool) ⊤ x = 1 ∧
        stableRelCommutatorLength (FreeGroup Bool) ⊤ x = 1 / 2) ∧
    (Nontrivial ↥(⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆ :
        Subgroup (Equiv.Perm (Fin 3))) ∧
      ∃ y : ↥(⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆ :
          Subgroup (Equiv.Perm (Fin 3))),
        relCommutatorLength (Equiv.Perm (Fin 3)) ⊤ y = 1 ∧
        stableRelCommutatorLength (Equiv.Perm (Fin 3)) ⊤ y = 0) := by
  refine ⟨?_, ?_⟩
  · let a := FreeGroup.of true; let b := FreeGroup.of false
    let x := relCommutatorElement (FreeGroup Bool) ⊤ a ⟨b, trivial⟩
    have hclG : commutatorLength (commutatorElementSubgroup a b) = 1 :=
      FreeGroup.commutatorLength_commutatorElementSubgroup_of_ne (by decide)
    have hcl : relCommutatorLength (FreeGroup Bool) ⊤ x = 1 := le_antisymm
      (relCommutatorLength_relCommutatorElement_le_one _ _ _ _)
      (hclG ▸ commutatorLength_le_relCommutatorLength x)
    have hsclG : stableCommutatorLength (commutatorElementSubgroup a b) = 1 / 2 :=
      FreeGroup.stableCommutatorLength_commutatorElementSubgroup_of_ne (by decide)
    have hscl_le : stableRelCommutatorLength (FreeGroup Bool) ⊤ x ≤ 1 / 2 :=
      (stableRelCommutatorLength_le_stableCommutatorLength (G := FreeGroup Bool) (N := ⊤)
        (commutatorElementSubgroup (⟨a, trivial⟩ : ↥(⊤ : Subgroup (FreeGroup Bool)))
          ⟨b, trivial⟩)).trans (stableCommutatorLength_commutatorElementSubgroup_le _ _)
    have hx_ne : x ≠ 1 := fun h ↦ by rw [h, relCommutatorLength_one] at hcl; norm_num at hcl
    exact ⟨⟨⟨x, 1, hx_ne⟩⟩, x, hcl, le_antisymm hscl_le
      (hsclG ▸ stableCommutatorLength_le_stableRelCommutatorLength x)⟩
  · let s₀₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let s₁₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let y := relCommutatorElement (Equiv.Perm (Fin 3)) ⊤ s₀₁ ⟨s₁₂, trivial⟩
    have hclG : commutatorLength (commutatorElementSubgroup s₀₁ s₁₂) = 1 :=
      commutatorLength_commutatorElementSubgroup_of_not_commute fun h ↦
        absurd (Equiv.Perm.ext_iff.mp h.eq 0) (by decide)
    have hcl : relCommutatorLength (Equiv.Perm (Fin 3)) ⊤ y = 1 := le_antisymm
      (relCommutatorLength_relCommutatorElement_le_one _ _ _ _)
      (hclG ▸ commutatorLength_le_relCommutatorLength y)
    have hy3 : y ^ 3 = 1 := Subtype.ext (Equiv.Perm.ext fun i ↦ by fin_cases i <;> decide)
    have hscl : stableRelCommutatorLength (Equiv.Perm (Fin 3)) ⊤ y = 0 := by
      have hp := stableRelCommutatorLength_pow y 3
      rw [hy3, stableRelCommutatorLength_one] at hp; push_cast at hp; linarith
    have hy_ne : y ≠ 1 := fun h ↦ by rw [h, relCommutatorLength_one] at hcl; norm_num at hcl
    exact ⟨⟨⟨y, 1, hy_ne⟩⟩, y, hcl, hscl⟩

end SeparationWitnesses

end Group
