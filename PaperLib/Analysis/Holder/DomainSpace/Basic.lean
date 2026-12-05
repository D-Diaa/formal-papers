module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HolderNorm
public import TauCeti.Analysis.Holder.Algebra
public import TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.Holder

/-!
# Domain Hölder Spaces `C^{0,α}(s, E)` and Higher-Order `C^{k,α}(Ω, E)` Theory

This module develops explicit domain-restricted Hölder seminorms, norms, Banach spaces, Banach
algebras, interpolation inequalities, compact embeddings, and higher-order `C^{k,α}(Ω)` predicates
for functions valued in a real normed vector space `E` on subsets `s` of a metric space `X`.

All constructions are built directly on top of the canonical `Mathlib` Hölder predicates
(`HolderOnWith`, `nnHolderNorm`) and the `TauCeti.HolderSpace` Banach space and algebra
infrastructure.

## Main declarations

* `DomainHolder.supNormOn`, `DomainHolder.holderSeminormOn`, `DomainHolder.holderNormOn`,
  `DomainHolder.MemHolderOn`: explicit supremum norm, `α`-Hölder seminorm, full Hölder norm, and
  membership predicate on a subset `s ⊆ X`, including `holderSeminormOn_eq_nnHolderNorm` and the
  Banach-algebra product bounds.
* `DomainHolder.holderSeminormOn_le_of_le`, `DomainHolder.holderSeminormOn_interpolate`: nesting
  on bounded domains and multiplicative interpolation of domain Hölder seminorms.
* `DomainHolder.DomainHolderSpace`: complete Banach space (and Banach algebra when `E` is a normed
  ring/algebra) of `α`-Hölder functions on `s ⊆ X`, isometric to `TauCeti.HolderSpace α s E`, with
  constructors `ofMemHolderOn` / `ofMemHolderOnPos`, bounded nesting operator `inclusionL`, and
  compact embeddings `toContinuousMapL` and `isCompactOperator_inclusionL` on compact sets `K`.
* `DomainHolder.MemCkHolderOn`, `DomainHolder.ckHolderNormOn`: higher-order `C^{k,α}(Ω)` predicate
  and norm on subsets of a real normed space.
* `DomainHolder.sqrt_memHolderOn_unitInterval`, `DomainHolder.not_memHolderOn_sqrt_one`,
  `DomainHolder.cubic_memCkHolderOn_unitIoo`: explicit membership and sharpness examples.
-/

public section

noncomputable section

namespace DomainHolder

open Filter Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff Pointwise

/-! ### Section 1: Explicit Domain Hölder Seminorm, Norm, and Predicate -/

section SupNormOn

variable {X E : Type*} [NormedAddCommGroup E]

/-- The supremum norm of a function `f : X → E` restricted to a subset `s : Set X`. -/
def supNormOn (s : Set X) (f : X → E) : ℝ := sSup ((fun x ↦ ‖f x‖) '' s)

/-- Definitional unfolding of `supNormOn`. -/
theorem supNormOn_def (s : Set X) (f : X → E) :
    supNormOn s f = sSup ((fun x ↦ ‖f x‖) '' s) := by rfl

/-- The domain supremum norm is always nonnegative. -/
theorem supNormOn_nonneg (s : Set X) (f : X → E) : 0 ≤ supNormOn s f :=
  Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _)

/-- The supremum norm on the empty set is zero. -/
@[simp, grind =]
theorem supNormOn_empty (f : X → E) : supNormOn (∅ : Set X) f = 0 := by simp [supNormOn]

/-- The supremum norm of the zero function is zero. -/
@[simp, grind =]
theorem supNormOn_zero (s : Set X) : supNormOn s (0 : X → E) = 0 := by
  rw [supNormOn_def]
  exact le_antisymm (Real.sSup_le (by rintro _ ⟨x, _, rfl⟩; simp) le_rfl)
    (Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; simp))

/-- Pointwise norm bound by `supNormOn` when `f` is bounded on `s`. -/
theorem norm_apply_le_supNormOn {s : Set X} {f : X → E}
    (hb : ∃ M : ℝ, ∀ x ∈ s, ‖f x‖ ≤ M) {x : X} (hx : x ∈ s) : ‖f x‖ ≤ supNormOn s f := by
  rcases hb with ⟨M, hM⟩
  exact le_csSup ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hM y hy⟩ ⟨x, hx, rfl⟩

/-- Upper bound for `supNormOn` from a nonnegative pointwise bound. -/
theorem supNormOn_le {s : Set X} {f : X → E} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ s, ‖f x‖ ≤ M) : supNormOn s f ≤ M :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hM

/-- Characterization of upper bounds on `supNormOn` for bounded functions. -/
theorem supNormOn_le_iff {s : Set X} {f : X → E} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∃ M₀ : ℝ, ∀ x ∈ s, ‖f x‖ ≤ M₀) :
    supNormOn s f ≤ M ↔ ∀ x ∈ s, ‖f x‖ ≤ M :=
  ⟨fun h _ hx ↦ (norm_apply_le_supNormOn hb hx).trans h, supNormOn_le hM⟩

/-- Triangle inequality for `supNormOn` on bounded functions. -/
theorem supNormOn_add_le {s : Set X} {f g : X → E}
    (hf : ∃ M : ℝ, ∀ x ∈ s, ‖f x‖ ≤ M) (hg : ∃ M : ℝ, ∀ x ∈ s, ‖g x‖ ≤ M) :
    supNormOn s (f + g) ≤ supNormOn s f + supNormOn s g := by
  refine supNormOn_le (add_nonneg (supNormOn_nonneg s f) (supNormOn_nonneg s g)) fun x hx ↦ ?_
  calc ‖(f + g) x‖ = ‖f x + g x‖ := rfl
    _ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ supNormOn s f + supNormOn s g :=
        add_le_add (norm_apply_le_supNormOn hf hx) (norm_apply_le_supNormOn hg hx)

/-- Negation invariance of `supNormOn`. -/
@[simp, grind =]
theorem supNormOn_neg (s : Set X) (f : X → E) : supNormOn s (-f) = supNormOn s f := by
  simp [supNormOn]

/-- Positive homogeneity of `supNormOn` under real scalar multiplication. -/
theorem supNormOn_smul [NormedSpace ℝ E] (c : ℝ) (s : Set X) (f : X → E) :
    supNormOn s (c • f) = |c| * supNormOn s f := by
  have himg : ((fun x ↦ ‖(c • f) x‖) '' s) = |c| • ((fun x ↦ ‖f x‖) '' s) := by
    ext r
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨‖f x‖, ⟨x, hx, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩⟩
  rw [supNormOn_def, supNormOn_def, himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

/-- Monotonicity of `supNormOn` with respect to domain inclusion. -/
theorem supNormOn_mono {s t : Set X} {f : X → E} (hts : t ⊆ s)
    (hs : ∃ M : ℝ, ∀ x ∈ s, ‖f x‖ ≤ M) : supNormOn t f ≤ supNormOn s f :=
  supNormOn_le (supNormOn_nonneg s f) fun _ hx ↦ norm_apply_le_supNormOn hs (hts hx)

end SupNormOn

section DomainSeminorms

variable {α β : ℝ≥0} {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]

/-- The explicit `α`-Hölder seminorm of `f : X → E` on a subset `s : Set X`. -/
def holderSeminormOn (α : ℝ≥0) (s : Set X) (f : X → E) : ℝ :=
  sSup { r : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ r = ‖f x - f y‖ / dist x y ^ (α : ℝ) }

/-- Definitional unfolding of `holderSeminormOn`. -/
theorem holderSeminormOn_def (α : ℝ≥0) (s : Set X) (f : X → E) :
    holderSeminormOn α s f =
      sSup { r : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ r = ‖f x - f y‖ / dist x y ^ (α : ℝ) } := by
  rfl

private theorem memHolder_domRestrict_iff (α : ℝ≥0) (s : Set X) (f : X → E) :
    MemHolder α (s.domRestrict f) ↔ ∃ C : ℝ≥0, HolderOnWith C α f s := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    simpa [Set.domRestrict_apply, Subtype.dist_eq] using hC.dist_le ⟨x, hx⟩ ⟨y, hy⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, fun x y ↦ ?_⟩
    simpa [Set.domRestrict_apply, Subtype.edist_eq] using hC x.1 x.2 y.1 y.2

private theorem bddAbove_holderQuotients_iff (α : ℝ≥0) (s : Set X) (f : X → E) :
    BddAbove { r : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ r = ‖f x - f y‖ / dist x y ^ (α : ℝ) } ↔
      MemHolder α (s.domRestrict f) := by
  rw [memHolder_domRestrict_iff]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨(max M 0).toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy
      simp only [dist_self]
      positivity
    · have hpos : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
      have hr : ‖f x - f y‖ / dist x y ^ (α : ℝ) ≤ M :=
        hM ⟨x, hx, y, hy, hxy, rfl⟩
      have hle : ‖f x - f y‖ / dist x y ^ (α : ℝ) ≤ ((max M 0).toNNReal : ℝ) := by
        rw [Real.coe_toNNReal _ (le_max_right M 0)]
        exact hr.trans (le_max_left M 0)
      rw [dist_eq_norm]
      exact (div_le_iff₀ hpos).mp hle
  · rintro ⟨C, hC⟩
    refine ⟨(C : ℝ), ?_⟩
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    have hpos : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
    rw [div_le_iff₀ hpos, ← dist_eq_norm]
    exact (holderOnWith_iff_dist_le.mp hC) x hx y hy

/-- The explicit domain Hölder seminorm coincides with the canonical `Mathlib` `nnHolderNorm` of
the restriction `s.domRestrict f` for every function `f`, subset `s`, and exponent `α`. -/
theorem holderSeminormOn_eq_nnHolderNorm (α : ℝ≥0) (s : Set X) (f : X → E) :
    holderSeminormOn α s f = (nnHolderNorm α (s.domRestrict f) : ℝ) := by
  set S : Set ℝ :=
    { r : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ r = ‖f x - f y‖ / dist x y ^ (α : ℝ) } with hS_def
  change sSup S = (nnHolderNorm α (s.domRestrict f) : ℝ)
  by_cases hmem : MemHolder α (s.domRestrict f)
  · have hbdd : BddAbove S := (bddAbove_holderQuotients_iff α s f).mpr hmem
    have hSnonneg : ∀ r ∈ S, 0 ≤ r := by
      rintro _ ⟨x, _, y, _, _, rfl⟩
      positivity
    have hsSup_nonneg : 0 ≤ sSup S := Real.sSup_nonneg hSnonneg
    apply le_antisymm
    · refine Real.sSup_le ?_ (NNReal.coe_nonneg _)
      rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
      have hpos : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
      rw [div_le_iff₀ hpos, ← dist_eq_norm]
      simpa [Set.domRestrict_apply, Subtype.dist_eq] using
        hmem.holderWith.dist_le ⟨x, hx⟩ ⟨y, hy⟩
    · have hhold : HolderWith (sSup S).toNNReal α (s.domRestrict f) := by
        rw [← holderOnWith_univ]
        refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
        by_cases hxy : (x : X) = (y : X)
        · have : x = y := Subtype.ext hxy
          subst this
          simp only [dist_self]
          positivity
        · have hpos : 0 < dist (x : X) (y : X) ^ (α : ℝ) :=
            Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
          have hle : ‖f x - f y‖ / dist (x : X) (y : X) ^ (α : ℝ) ≤ sSup S :=
            le_csSup hbdd ⟨x, x.2, y, y.2, hxy, rfl⟩
          rw [Set.domRestrict_apply, Set.domRestrict_apply, dist_eq_norm, Subtype.dist_eq,
            Real.coe_toNNReal _ hsSup_nonneg]
          exact (div_le_iff₀ hpos).mp hle
      have hnn : nnHolderNorm α (s.domRestrict f) ≤ (sSup S).toNNReal := hhold.nnholderNorm_le
      calc (nnHolderNorm α (s.domRestrict f) : ℝ)
          ≤ ((sSup S).toNNReal : ℝ) := by exact_mod_cast hnn
        _ = sSup S := Real.coe_toNNReal _ hsSup_nonneg
  · have hnbdd : ¬ BddAbove S := by
      rwa [bddAbove_holderQuotients_iff]
    rw [Real.sSup_of_not_bddAbove hnbdd]
    have htop : eHolderNorm α (s.domRestrict f) = ⊤ := eHolderNorm_eq_top.mpr hmem
    simp [nnHolderNorm, htop]

/-- The domain Hölder seminorm is always nonnegative. -/
theorem holderSeminormOn_nonneg (α : ℝ≥0) (s : Set X) (f : X → E) :
    0 ≤ holderSeminormOn α s f := by
  rw [holderSeminormOn_eq_nnHolderNorm]
  exact NNReal.coe_nonneg _

/-- The domain Hölder seminorm of the zero function is zero. -/
@[simp, grind =]
theorem holderSeminormOn_zero (α : ℝ≥0) (s : Set X) :
    holderSeminormOn α s (0 : X → E) = 0 := by
  rw [holderSeminormOn_eq_nnHolderNorm]
  have : s.domRestrict (0 : X → E) = 0 := rfl
  simp [this]

/-- The domain Hölder seminorm of a constant function is zero. -/
@[simp]
theorem holderSeminormOn_const (α : ℝ≥0) (s : Set X) (c : E) :
    holderSeminormOn α s (fun _ ↦ c) = 0 := by
  rw [holderSeminormOn_eq_nnHolderNorm]
  have : s.domRestrict (fun _ : X ↦ c) = Function.const s c := rfl
  simp [this]

/-- Negation invariance of `holderSeminormOn`. -/
@[simp, grind =]
theorem holderSeminormOn_neg (α : ℝ≥0) (s : Set X) (f : X → E) :
    holderSeminormOn α s (-f) = holderSeminormOn α s f := by
  simp only [holderSeminormOn_def, Pi.neg_apply]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦
    exists_congr fun y ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hnorm : ‖-f x - -f y‖ = ‖f x - f y‖ := by
    rw [show -f x - -f y = -(f x - f y) by abel, norm_neg]
  rw [hnorm]

/-- Positive homogeneity of `holderSeminormOn` under real scalar multiplication. -/
theorem holderSeminormOn_smul [NormedSpace ℝ E] (α : ℝ≥0) (s : Set X) (c : ℝ) (f : X → E) :
    holderSeminormOn α s (c • f) = |c| * holderSeminormOn α s f := by
  rw [holderSeminormOn_eq_nnHolderNorm, holderSeminormOn_eq_nnHolderNorm]
  have hres : s.domRestrict (c • f) = c • s.domRestrict f := rfl
  rw [hres]
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hf : MemHolder α (s.domRestrict f)
    · rw [hf.nnHolderNorm_smul c, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
    · have hcf : ¬ MemHolder α (c • s.domRestrict f) := by
        rwa [MemHolder.smul_iff (by simp [hc])]
      have h1 : eHolderNorm α (s.domRestrict f) = ⊤ := eHolderNorm_eq_top.mpr hf
      have h2 : eHolderNorm α (c • s.domRestrict f) = ⊤ := eHolderNorm_eq_top.mpr hcf
      simp [nnHolderNorm, h1, h2]

/-- Subadditivity of `holderSeminormOn` on Hölder functions. -/
theorem holderSeminormOn_add_le {s : Set X} {f g : X → E}
    (hf : ∃ C : ℝ≥0, HolderOnWith C α f s) (hg : ∃ D : ℝ≥0, HolderOnWith D α g s) :
    holderSeminormOn α s (f + g) ≤ holderSeminormOn α s f + holderSeminormOn α s g := by
  rw [holderSeminormOn_eq_nnHolderNorm, holderSeminormOn_eq_nnHolderNorm,
    holderSeminormOn_eq_nnHolderNorm]
  have hf' : MemHolder α (s.domRestrict f) := (memHolder_domRestrict_iff α s f).mpr hf
  have hg' : MemHolder α (s.domRestrict g) := (memHolder_domRestrict_iff α s g).mpr hg
  have hres : s.domRestrict (f + g) = s.domRestrict f + s.domRestrict g := rfl
  rw [hres]
  exact_mod_cast hf'.nnHolderNorm_add_le hg'

/-- Pointwise Hölder increment bound by `holderSeminormOn`. -/
theorem norm_sub_le_holderSeminormOn_mul {s : Set X} {f : X → E}
    (hf : ∃ C : ℝ≥0, HolderOnWith C α f s) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ holderSeminormOn α s f * dist x y ^ (α : ℝ) := by
  rw [holderSeminormOn_eq_nnHolderNorm, ← dist_eq_norm]
  have hf' : MemHolder α (s.domRestrict f) := (memHolder_domRestrict_iff α s f).mpr hf
  simpa [Set.domRestrict_apply, Subtype.dist_eq] using hf'.holderWith.dist_le ⟨x, hx⟩ ⟨y, hy⟩

/-- Upper bound for `holderSeminormOn` from a nonnegative pointwise Hölder constant. -/
theorem holderSeminormOn_le {s : Set X} {f : X → E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * dist x y ^ (α : ℝ)) :
    holderSeminormOn α s f ≤ C := by
  rw [holderSeminormOn_eq_nnHolderNorm]
  have hhold : HolderWith C.toNNReal α (s.domRestrict f) := by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    rw [Set.domRestrict_apply, Set.domRestrict_apply, dist_eq_norm, Subtype.dist_eq,
      Real.coe_toNNReal _ hC]
    exact h x x.2 y y.2
  calc (nnHolderNorm α (s.domRestrict f) : ℝ)
      ≤ (C.toNNReal : ℝ) := by exact_mod_cast hhold.nnholderNorm_le
    _ = C := Real.coe_toNNReal _ hC

/-- Characterization of upper bounds on `holderSeminormOn` for Hölder functions. -/
theorem holderSeminormOn_le_iff {s : Set X} {f : X → E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∃ C₀ : ℝ≥0, HolderOnWith C₀ α f s) :
    holderSeminormOn α s f ≤ C ↔
      ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * dist x y ^ (α : ℝ) := by
  refine ⟨fun h x hx y hy ↦ ?_, holderSeminormOn_le hC⟩
  exact (norm_sub_le_holderSeminormOn_mul hf hx hy).trans
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg dist_nonneg _))

/-- Monotonicity of `holderSeminormOn` with respect to domain inclusion. -/
theorem holderSeminormOn_mono {s t : Set X} {f : X → E} (hts : t ⊆ s)
    (hf : ∃ C : ℝ≥0, HolderOnWith C α f s) :
    holderSeminormOn α t f ≤ holderSeminormOn α s f :=
  holderSeminormOn_le (holderSeminormOn_nonneg α s f) fun _ hx _ hy ↦
    norm_sub_le_holderSeminormOn_mul hf (hts hx) (hts hy)

/-- The full `α`-Hölder norm on a domain `s`, equal to `supNormOn + holderSeminormOn`. -/
def holderNormOn (α : ℝ≥0) (s : Set X) (f : X → E) : ℝ :=
  supNormOn s f + holderSeminormOn α s f

/-- Definitional unfolding of `holderNormOn`. -/
theorem holderNormOn_def (α : ℝ≥0) (s : Set X) (f : X → E) :
    holderNormOn α s f = supNormOn s f + holderSeminormOn α s f := by rfl

/-- The domain Hölder norm is always nonnegative. -/
theorem holderNormOn_nonneg (α : ℝ≥0) (s : Set X) (f : X → E) : 0 ≤ holderNormOn α s f :=
  add_nonneg (supNormOn_nonneg s f) (holderSeminormOn_nonneg α s f)

/-- The domain Hölder norm of the zero function is zero. -/
@[simp, grind =]
theorem holderNormOn_zero (α : ℝ≥0) (s : Set X) : holderNormOn α s (0 : X → E) = 0 := by
  simp [holderNormOn]

/-- The domain supremum norm is bounded by the full domain Hölder norm. -/
theorem supNormOn_le_holderNormOn (α : ℝ≥0) (s : Set X) (f : X → E) :
    supNormOn s f ≤ holderNormOn α s f :=
  le_add_of_nonneg_right (holderSeminormOn_nonneg α s f)

/-- The domain Hölder seminorm is bounded by the full domain Hölder norm. -/
theorem holderSeminormOn_le_holderNormOn (α : ℝ≥0) (s : Set X) (f : X → E) :
    holderSeminormOn α s f ≤ holderNormOn α s f :=
  le_add_of_nonneg_left (supNormOn_nonneg s f)

/-- Negation invariance of `holderNormOn`. -/
@[simp, grind =]
theorem holderNormOn_neg (α : ℝ≥0) (s : Set X) (f : X → E) :
    holderNormOn α s (-f) = holderNormOn α s f := by simp [holderNormOn]

/-- Positive homogeneity of `holderNormOn` under real scalar multiplication. -/
theorem holderNormOn_smul [NormedSpace ℝ E] (α : ℝ≥0) (s : Set X) (c : ℝ) (f : X → E) :
    holderNormOn α s (c • f) = |c| * holderNormOn α s f := by
  simp only [holderNormOn_def, supNormOn_smul, holderSeminormOn_smul, mul_add]

/-- Predicate asserting that `f : X → E` is bounded and `α`-Hölder continuous on `s`. -/
def MemHolderOn (α : ℝ≥0) (s : Set X) (f : X → E) : Prop :=
  (∃ M : ℝ, ∀ x ∈ s, ‖f x‖ ≤ M) ∧ ∃ C : ℝ≥0, HolderOnWith C α f s

/-- Definitional unfolding of `MemHolderOn`. -/
theorem memHolderOn_def (α : ℝ≥0) (s : Set X) (f : X → E) :
    MemHolderOn α s f =
      ((∃ M : ℝ, ∀ x ∈ s, ‖f x‖ ≤ M) ∧ ∃ C : ℝ≥0, HolderOnWith C α f s) := by rfl

/-- Equivalence form of `MemHolderOn`. -/
theorem memHolderOn_iff (α : ℝ≥0) (s : Set X) (f : X → E) :
    MemHolderOn α s f ↔
      (∃ M : ℝ, ∀ x ∈ s, ‖f x‖ ≤ M) ∧ ∃ C : ℝ≥0, HolderOnWith C α f s := by rfl

/-- Monotonicity of `holderNormOn` with respect to domain inclusion. -/
theorem holderNormOn_mono {s t : Set X} {f : X → E} (hts : t ⊆ s) (hf : MemHolderOn α s f) :
    holderNormOn α t f ≤ holderNormOn α s f :=
  add_le_add (supNormOn_mono hts hf.1) (holderSeminormOn_mono hts hf.2)

/-- Triangle inequality for `holderNormOn` on `MemHolderOn` functions. -/
theorem holderNormOn_add_le {s : Set X} {f g : X → E}
    (hf : MemHolderOn α s f) (hg : MemHolderOn α s g) :
    holderNormOn α s (f + g) ≤ holderNormOn α s f + holderNormOn α s g := by
  have h1 := supNormOn_add_le hf.1 hg.1
  have h2 := holderSeminormOn_add_le hf.2 hg.2
  simp only [holderNormOn_def]; linarith

/-- The zero function belongs to `MemHolderOn`. -/
theorem memHolderOn_zero (α : ℝ≥0) (s : Set X) : MemHolderOn α s (0 : X → E) :=
  ⟨⟨0, fun _ _ ↦ by simp⟩, ⟨0, HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp⟩⟩

/-- Constant functions belong to `MemHolderOn`. -/
theorem memHolderOn_const (α : ℝ≥0) (s : Set X) (c : E) :
    MemHolderOn α s (fun _ ↦ c) :=
  ⟨⟨‖c‖, fun _ _ ↦ le_rfl⟩, ⟨0, HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp⟩⟩

/-- Closure of `MemHolderOn` under addition. -/
theorem MemHolderOn.add {s : Set X} {f g : X → E}
    (hf : MemHolderOn α s f) (hg : MemHolderOn α s g) :
    MemHolderOn α s (f + g) := by
  rcases hf with ⟨⟨Mf, hMf⟩, ⟨Cf, hCf⟩⟩
  rcases hg with ⟨⟨Mg, hMg⟩, ⟨Cg, hCg⟩⟩
  refine ⟨⟨Mf + Mg, fun x hx ↦ (norm_add_le _ _).trans (add_le_add (hMf x hx) (hMg x hx))⟩,
    ⟨Cf + Cg, hCf.add hCg⟩⟩

/-- Closure of `MemHolderOn` under subtraction. -/
theorem MemHolderOn.sub {s : Set X} {f g : X → E}
    (hf : MemHolderOn α s f) (hg : MemHolderOn α s g) :
    MemHolderOn α s (f - g) := by
  rcases hf with ⟨⟨Mf, hMf⟩, ⟨Cf, hCf⟩⟩
  rcases hg with ⟨⟨Mg, hMg⟩, ⟨Cg, hCg⟩⟩
  refine ⟨⟨Mf + Mg, fun x hx ↦ (norm_sub_le _ _).trans (add_le_add (hMf x hx) (hMg x hx))⟩,
    ⟨Cf + Cg, hCf.sub hCg⟩⟩

/-- Closure of `MemHolderOn` under negation. -/
theorem MemHolderOn.neg {s : Set X} {f : X → E} (hf : MemHolderOn α s f) :
    MemHolderOn α s (-f) := by
  simpa using (memHolderOn_zero α s).sub hf

/-- Closure of `MemHolderOn` under real scalar multiplication. -/
theorem MemHolderOn.smul [NormedSpace ℝ E] {s : Set X} {f : X → E}
    (c : ℝ) (hf : MemHolderOn α s f) : MemHolderOn α s (c • f) := by
  rcases hf with ⟨⟨M, hM⟩, ⟨C, hC⟩⟩
  refine ⟨⟨|c| * max M 0, fun x hx ↦ ?_⟩, ⟨‖c‖₊ * C, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩⟩
  · rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left _ _)) (abs_nonneg c)
  · rw [Pi.smul_apply, Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul,
      coe_nnNorm, mul_assoc]
    have hxy := (holderOnWith_iff_dist_le.mp hC) x hx y hy
    rw [dist_eq_norm] at hxy
    exact mul_le_mul_of_nonneg_left hxy (norm_nonneg c)

/-- Restriction of `MemHolderOn` to a subset. -/
theorem MemHolderOn.mono {s t : Set X} {f : X → E}
    (hf : MemHolderOn α s f) (hts : t ⊆ s) : MemHolderOn α t f :=
  ⟨let ⟨M, hM⟩ := hf.1; ⟨M, fun x hx ↦ hM x (hts hx)⟩,
   let ⟨C, hC⟩ := hf.2; ⟨C, hC.mono hts⟩⟩

/-- Every `α`-Hölder function on `s` with `0 < α` is continuous on `s`. -/
theorem MemHolderOn.continuousOn {s : Set X} {f : X → E}
    (hf : MemHolderOn α s f) (hα : 0 < α) : ContinuousOn f s := by
  rcases hf.2 with ⟨C, hC⟩
  exact hC.continuousOn hα

/-- The function satisfies `HolderOnWith` with its exact domain Hölder seminorm. -/
theorem MemHolderOn.holderOnWith_seminorm {s : Set X} {f : X → E}
    (hf : MemHolderOn α s f) :
    HolderOnWith (holderSeminormOn α s f).toNNReal α f s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, Real.coe_toNNReal _ (holderSeminormOn_nonneg α s f)]
  exact norm_sub_le_holderSeminormOn_mul hf.2 hx hy

section ProductEstimate

variable {A : Type*} [NormedRing A]

omit [MetricSpace X] in
/-- Supremum norm of a pointwise product on `s`. -/
theorem supNormOn_mul_le {s : Set X} {f g : X → A}
    (hf : ∃ M : ℝ, ∀ x ∈ s, ‖f x‖ ≤ M) (hg : ∃ M : ℝ, ∀ x ∈ s, ‖g x‖ ≤ M) :
    supNormOn s (f * g) ≤ supNormOn s f * supNormOn s g := by
  refine supNormOn_le (mul_nonneg (supNormOn_nonneg s f) (supNormOn_nonneg s g)) fun x hx ↦ ?_
  calc ‖(f * g) x‖
      = ‖f x * g x‖ := rfl
    _ ≤ ‖f x‖ * ‖g x‖ := norm_mul_le _ _
    _ ≤ supNormOn s f * supNormOn s g :=
        mul_le_mul (norm_apply_le_supNormOn hf hx) (norm_apply_le_supNormOn hg hx)
          (norm_nonneg _) (supNormOn_nonneg s f)

private theorem norm_mul_sub_le {s : Set X} {f g : X → A}
    (hf : MemHolderOn α s f) (hg : MemHolderOn α s g) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ‖(f * g) x - (f * g) y‖ ≤
      (supNormOn s f * holderSeminormOn α s g + holderSeminormOn α s f * supNormOn s g) *
        dist x y ^ (α : ℝ) := by
  have hsplit : (f * g) x - (f * g) y = f x * (g x - g y) + (f x - f y) * g y := by
    simp only [Pi.mul_apply, mul_sub, sub_mul]; abel
  rw [hsplit]
  have h1 : ‖f x * (g x - g y)‖ ≤
      supNormOn s f * (holderSeminormOn α s g * dist x y ^ (α : ℝ)) :=
    (norm_mul_le _ _).trans (mul_le_mul (norm_apply_le_supNormOn hf.1 hx)
      (norm_sub_le_holderSeminormOn_mul hg.2 hx hy) (norm_nonneg _) (supNormOn_nonneg s f))
  have h2 : ‖(f x - f y) * g y‖ ≤
      (holderSeminormOn α s f * dist x y ^ (α : ℝ)) * supNormOn s g :=
    (norm_mul_le _ _).trans (mul_le_mul (norm_sub_le_holderSeminormOn_mul hf.2 hx hy)
      (norm_apply_le_supNormOn hg.1 hy) (norm_nonneg _)
      (mul_nonneg (holderSeminormOn_nonneg α s f) (Real.rpow_nonneg dist_nonneg _)))
  calc ‖f x * (g x - g y) + (f x - f y) * g y‖
      ≤ ‖f x * (g x - g y)‖ + ‖(f x - f y) * g y‖ := norm_add_le _ _
    _ ≤ supNormOn s f * (holderSeminormOn α s g * dist x y ^ (α : ℝ)) +
        (holderSeminormOn α s f * dist x y ^ (α : ℝ)) * supNormOn s g := add_le_add h1 h2
    _ = (supNormOn s f * holderSeminormOn α s g + holderSeminormOn α s f * supNormOn s g) *
        dist x y ^ (α : ℝ) := by ring

/-- Closure of `MemHolderOn` under pointwise multiplication in a normed ring. -/
theorem MemHolderOn.mul {s : Set X} {f g : X → A}
    (hf : MemHolderOn α s f) (hg : MemHolderOn α s g) :
    MemHolderOn α s (f * g) := by
  have hM : ∃ M : ℝ, ∀ x ∈ s, ‖(f * g) x‖ ≤ M :=
    ⟨supNormOn s f * supNormOn s g, fun x hx ↦
      (norm_mul_le _ _).trans (mul_le_mul (norm_apply_le_supNormOn hf.1 hx)
        (norm_apply_le_supNormOn hg.1 hx) (norm_nonneg _) (supNormOn_nonneg s f))⟩
  have hCnonneg :
      0 ≤ supNormOn s f * holderSeminormOn α s g + holderSeminormOn α s f * supNormOn s g :=
    add_nonneg (mul_nonneg (supNormOn_nonneg s f) (holderSeminormOn_nonneg α s g))
      (mul_nonneg (holderSeminormOn_nonneg α s f) (supNormOn_nonneg s g))
  refine ⟨hM, ⟨(supNormOn s f * holderSeminormOn α s g +
      holderSeminormOn α s f * supNormOn s g).toNNReal,
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩⟩
  rw [dist_eq_norm, Real.coe_toNNReal _ hCnonneg]
  exact norm_mul_sub_le hf hg hx hy

/-- Leibniz product estimate for `holderSeminormOn` in a normed ring. -/
theorem holderSeminormOn_mul_le {s : Set X} {f g : X → A}
    (hf : MemHolderOn α s f) (hg : MemHolderOn α s g) :
    holderSeminormOn α s (f * g) ≤
      supNormOn s f * holderSeminormOn α s g + holderSeminormOn α s f * supNormOn s g :=
  holderSeminormOn_le
    (add_nonneg (mul_nonneg (supNormOn_nonneg s f) (holderSeminormOn_nonneg α s g))
      (mul_nonneg (holderSeminormOn_nonneg α s f) (supNormOn_nonneg s g)))
    fun _ hx _ hy ↦ norm_mul_sub_le hf hg hx hy

/-- Submultiplicativity of the full domain Hölder norm in a normed ring. -/
theorem holderNormOn_mul_le {s : Set X} {f g : X → A}
    (hf : MemHolderOn α s f) (hg : MemHolderOn α s g) :
    holderNormOn α s (f * g) ≤ holderNormOn α s f * holderNormOn α s g := by
  have h1 := supNormOn_mul_le hf.1 hg.1
  have h2 := holderSeminormOn_mul_le hf hg
  have h3 : 0 ≤ holderSeminormOn α s f * holderSeminormOn α s g :=
    mul_nonneg (holderSeminormOn_nonneg α s f) (holderSeminormOn_nonneg α s g)
  simp only [holderNormOn_def]
  nlinarith

end ProductEstimate

/-! ### Section 2: Nesting & Interpolation on Domains -/

/-- On a bounded domain `s`, lowering the Hölder exponent from `β` to `α ≤ β` scales the seminorm
by at most `(Metric.diam s) ^ (β - α)`. -/
theorem holderSeminormOn_le_of_le {s : Set X} {f : X → E}
    (hs : Bornology.IsBounded s) (hαβ : α ≤ β) (hf : MemHolderOn β s f) :
    holderSeminormOn α s f ≤ holderSeminormOn β s f * (Metric.diam s) ^ ((β : ℝ) - α) := by
  have hH : 0 ≤ holderSeminormOn β s f := holderSeminormOn_nonneg β s f
  have hC : 0 ≤ holderSeminormOn β s f * (Metric.diam s) ^ ((β : ℝ) - α) :=
    mul_nonneg hH (Real.rpow_nonneg Metric.diam_nonneg _)
  refine holderSeminormOn_le hC fun x hx y hy ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)
  · have hpos : 0 < dist x y := dist_pos.mpr hxy
    have hsub : 0 ≤ (β : ℝ) - α := sub_nonneg.mpr (by exact_mod_cast hαβ)
    have hpow : dist x y ^ (β : ℝ) = dist x y ^ (α : ℝ) * dist x y ^ ((β : ℝ) - α) := by
      rw [← Real.rpow_add hpos, add_sub_cancel]
    have hdiam : dist x y ^ ((β : ℝ) - α) ≤ (Metric.diam s) ^ ((β : ℝ) - α) :=
      Real.rpow_le_rpow dist_nonneg (Metric.dist_le_diam_of_mem hs hx hy) hsub
    calc ‖f x - f y‖
        ≤ holderSeminormOn β s f * dist x y ^ (β : ℝ) :=
          norm_sub_le_holderSeminormOn_mul hf.2 hx hy
      _ = holderSeminormOn β s f * (dist x y ^ (α : ℝ) * dist x y ^ ((β : ℝ) - α)) := by
          rw [hpow]
      _ ≤ holderSeminormOn β s f * (dist x y ^ (α : ℝ) * (Metric.diam s) ^ ((β : ℝ) - α)) := by
          gcongr
      _ = (holderSeminormOn β s f * (Metric.diam s) ^ ((β : ℝ) - α)) * dist x y ^ (α : ℝ) := by
          ring

/-- On a bounded domain `s`, `MemHolderOn β s f` implies `MemHolderOn α s f` for all `α ≤ β`. -/
theorem MemHolderOn.of_le {s : Set X} {f : X → E}
    (hs : Bornology.IsBounded s) (hαβ : α ≤ β) (hf : MemHolderOn β s f) :
    MemHolderOn α s f :=
  ⟨hf.1, HolderOnWith.exists_holderOnWith_of_le hf.2 hαβ hs⟩

/-- Multiplicative interpolation inequality for domain Hölder seminorms: for `θ ∈ [0, 1]` and
any `β : ℝ≥0`, `[f]_{θβ, s} ≤ 2^{1-θ} ‖f‖_{∞, s}^{1-θ} [f]_{β, s}^{θ}`. -/
theorem holderSeminormOn_interpolate {θ β : ℝ≥0} {s : Set X} {f : X → E}
    (hθ : θ ≤ 1) (hf : MemHolderOn β s f) :
    holderSeminormOn (θ * β) s f ≤
      (2 : ℝ) ^ (1 - (θ : ℝ)) * supNormOn s f ^ (1 - (θ : ℝ)) *
        holderSeminormOn β s f ^ (θ : ℝ) := by
  have hM : 0 ≤ supNormOn s f := supNormOn_nonneg s f
  have hH : 0 ≤ holderSeminormOn β s f := holderSeminormOn_nonneg β s f
  have hθ0 : (0 : ℝ) ≤ (θ : ℝ) := NNReal.coe_nonneg θ
  have h1θ : (0 : ℝ) ≤ 1 - (θ : ℝ) := sub_nonneg.mpr (by exact_mod_cast hθ)
  have hC : 0 ≤ (2 : ℝ) ^ (1 - (θ : ℝ)) * supNormOn s f ^ (1 - (θ : ℝ)) *
      holderSeminormOn β s f ^ (θ : ℝ) := by positivity
  refine holderSeminormOn_le hC fun x hx y hy ↦ ?_
  by_cases hfg : ‖f x - f y‖ = 0
  · rw [hfg]
    exact mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)
  · have hpos : 0 < ‖f x - f y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfg)
    have hsup : ‖f x - f y‖ ≤ 2 * supNormOn s f := by
      have hx' := norm_apply_le_supNormOn hf.1 hx
      have hy' := norm_apply_le_supNormOn hf.1 hy
      linarith [norm_sub_le (f x) (f y)]
    have hhold : ‖f x - f y‖ ≤ holderSeminormOn β s f * dist x y ^ (β : ℝ) :=
      norm_sub_le_holderSeminormOn_mul hf.2 hx hy
    have hsplit : ‖f x - f y‖ = ‖f x - f y‖ ^ (1 - (θ : ℝ)) * ‖f x - f y‖ ^ (θ : ℝ) := by
      rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    have hA : ‖f x - f y‖ ^ (1 - (θ : ℝ)) ≤ (2 * supNormOn s f) ^ (1 - (θ : ℝ)) :=
      Real.rpow_le_rpow (norm_nonneg _) hsup h1θ
    have hB : ‖f x - f y‖ ^ (θ : ℝ) ≤
        (holderSeminormOn β s f * dist x y ^ (β : ℝ)) ^ (θ : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hhold hθ0
    calc ‖f x - f y‖
        = ‖f x - f y‖ ^ (1 - (θ : ℝ)) * ‖f x - f y‖ ^ (θ : ℝ) := hsplit
      _ ≤ (2 * supNormOn s f) ^ (1 - (θ : ℝ)) *
          (holderSeminormOn β s f * dist x y ^ (β : ℝ)) ^ (θ : ℝ) :=
          mul_le_mul hA hB (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (by positivity) _)
      _ = ((2 : ℝ) ^ (1 - (θ : ℝ)) * supNormOn s f ^ (1 - (θ : ℝ))) *
          (holderSeminormOn β s f ^ (θ : ℝ) * (dist x y ^ (β : ℝ)) ^ (θ : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hM,
            Real.mul_rpow hH (Real.rpow_nonneg dist_nonneg _)]
      _ = (2 : ℝ) ^ (1 - (θ : ℝ)) * supNormOn s f ^ (1 - (θ : ℝ)) *
          holderSeminormOn β s f ^ (θ : ℝ) * dist x y ^ ((θ * β : ℝ≥0) : ℝ) := by
          rw [← Real.rpow_mul dist_nonneg, NNReal.coe_mul, mul_comm (β : ℝ) (θ : ℝ)]
          ring

end DomainSeminorms

section NormedDomain

variable {X E : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E]

/-- On a normed group domain `X`, `holderSeminormOn` expresses distances via `‖x - y‖`. -/
theorem holderSeminormOn_eq_sSup_norm (α : ℝ≥0) (s : Set X) (f : X → E) :
    holderSeminormOn α s f =
      sSup { r : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ r = ‖f x - f y‖ / ‖x - y‖ ^ (α : ℝ) } := by
  simp only [holderSeminormOn_def, dist_eq_norm]

end NormedDomain

/-! ### Section 3: Complete Banach Space & Banach Algebra `DomainHolderSpace α s E` -/

/-- The Banach space `C^{0,α}(s, E)` of bounded continuous `α`-Hölder functions on a subset
`s : Set X`, wrapping the canonical `TauCeti.HolderSpace α s E`. -/
@[ext]
structure DomainHolderSpace (α : ℝ≥0) {X : Type*} [MetricSpace X] (s : Set X) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying `TauCeti.HolderSpace` element on the subtype `s`. -/
  toHolderSpace : TauCeti.HolderSpace α s E

namespace DomainHolderSpace

section NormedSpaceStructure

variable {α β : ℝ≥0} {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set X}

/-- The projection `toHolderSpace` is injective. -/
theorem toHolderSpace_injective :
    Function.Injective (toHolderSpace : DomainHolderSpace α s E → TauCeti.HolderSpace α s E) :=
  fun _ _ h ↦ DomainHolderSpace.ext h

/-- `FunLike` coercion of `DomainHolderSpace α s E` to functions `s → E`. -/
instance instFunLike : FunLike (DomainHolderSpace α s E) s E where
  coe f := (f.toHolderSpace : s → E)
  coe_injective _ _ h := toHolderSpace_injective (TauCeti.HolderSpace.ext (congrFun h))

/-- Pointwise extensionality for `DomainHolderSpace`. -/
theorem ext_apply {f g : DomainHolderSpace α s E} (h : ∀ x : s, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of a `DomainHolderSpace` element agrees with its underlying `HolderSpace`. -/
@[simp, grind =]
theorem coe_toHolderSpace (f : DomainHolderSpace α s E) (x : s) : f.toHolderSpace x = f x := rfl

/-- Evaluation of `DomainHolderSpace.mk`. -/
@[simp, grind =]
theorem mk_apply (f : TauCeti.HolderSpace α s E) (x : s) :
    (⟨f⟩ : DomainHolderSpace α s E) x = f x := rfl

/-- Zero element of `DomainHolderSpace`. -/
instance instZero : Zero (DomainHolderSpace α s E) := ⟨⟨0⟩⟩

/-- Pointwise addition on `DomainHolderSpace`. -/
instance instAdd : Add (DomainHolderSpace α s E) := ⟨fun f g ↦ ⟨f.toHolderSpace + g.toHolderSpace⟩⟩

/-- Pointwise negation on `DomainHolderSpace`. -/
instance instNeg : Neg (DomainHolderSpace α s E) := ⟨fun f ↦ ⟨-f.toHolderSpace⟩⟩

/-- Pointwise subtraction on `DomainHolderSpace`. -/
instance instSub : Sub (DomainHolderSpace α s E) := ⟨fun f g ↦ ⟨f.toHolderSpace - g.toHolderSpace⟩⟩

/-- Natural-number scalar multiplication on `DomainHolderSpace`. -/
instance instSMulNat : SMul ℕ (DomainHolderSpace α s E) := ⟨fun n f ↦ ⟨n • f.toHolderSpace⟩⟩

/-- Integer scalar multiplication on `DomainHolderSpace`. -/
instance instSMulInt : SMul ℤ (DomainHolderSpace α s E) := ⟨fun n f ↦ ⟨n • f.toHolderSpace⟩⟩

/-- Real scalar multiplication on `DomainHolderSpace`. -/
instance instSMulReal : SMul ℝ (DomainHolderSpace α s E) := ⟨fun c f ↦ ⟨c • f.toHolderSpace⟩⟩

/-- Projection `toHolderSpace` sends `0` to `0`. -/
@[simp, grind =]
theorem toHolderSpace_zero : (0 : DomainHolderSpace α s E).toHolderSpace = 0 := rfl

/-- Projection `toHolderSpace` preserves addition. -/
@[simp, grind =]
theorem toHolderSpace_add (f g : DomainHolderSpace α s E) :
    (f + g).toHolderSpace = f.toHolderSpace + g.toHolderSpace := rfl

/-- Projection `toHolderSpace` preserves negation. -/
@[simp, grind =]
theorem toHolderSpace_neg (f : DomainHolderSpace α s E) :
    (-f).toHolderSpace = -f.toHolderSpace := rfl

/-- Projection `toHolderSpace` preserves subtraction. -/
@[simp, grind =]
theorem toHolderSpace_sub (f g : DomainHolderSpace α s E) :
    (f - g).toHolderSpace = f.toHolderSpace - g.toHolderSpace := rfl

/-- Projection `toHolderSpace` preserves real scalar multiplication. -/
@[simp, grind =]
theorem toHolderSpace_smul (c : ℝ) (f : DomainHolderSpace α s E) :
    (c • f).toHolderSpace = c • f.toHolderSpace := rfl

/-- Pointwise evaluation of `0` in `DomainHolderSpace`. -/
@[simp, grind =]
theorem zero_apply (x : s) : (0 : DomainHolderSpace α s E) x = 0 :=
  TauCeti.HolderSpace.zero_apply x

/-- Pointwise evaluation of `f + g` in `DomainHolderSpace`. -/
@[simp, grind =]
theorem add_apply (f g : DomainHolderSpace α s E) (x : s) : (f + g) x = f x + g x :=
  TauCeti.HolderSpace.add_apply f.toHolderSpace g.toHolderSpace x

/-- Pointwise evaluation of `-f` in `DomainHolderSpace`. -/
@[simp, grind =]
theorem neg_apply (f : DomainHolderSpace α s E) (x : s) : (-f) x = -f x :=
  TauCeti.HolderSpace.neg_apply f.toHolderSpace x

/-- Pointwise evaluation of `f - g` in `DomainHolderSpace`. -/
@[simp, grind =]
theorem sub_apply (f g : DomainHolderSpace α s E) (x : s) : (f - g) x = f x - g x :=
  TauCeti.HolderSpace.sub_apply f.toHolderSpace g.toHolderSpace x

/-- Pointwise evaluation of `c • f` in `DomainHolderSpace`. -/
@[simp, grind =]
theorem smul_apply (c : ℝ) (f : DomainHolderSpace α s E) (x : s) : (c • f) x = c • f x :=
  TauCeti.HolderSpace.smul_apply c f.toHolderSpace x

/-- Additive commutative group structure on `DomainHolderSpace`. -/
instance instAddCommGroup : AddCommGroup (DomainHolderSpace α s E) :=
  toHolderSpace_injective.addCommGroup toHolderSpace rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `DomainHolderSpace`. -/
instance instModule : Module ℝ (DomainHolderSpace α s E) :=
  toHolderSpace_injective.module ℝ
    { toFun := toHolderSpace, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Norm on `DomainHolderSpace` induced from `TauCeti.HolderSpace`. -/
instance instNorm : Norm (DomainHolderSpace α s E) := ⟨fun f ↦ ‖f.toHolderSpace‖⟩

/-- Distance on `DomainHolderSpace` induced from `TauCeti.HolderSpace`. -/
instance instDist : Dist (DomainHolderSpace α s E) :=
  ⟨fun f g ↦ dist f.toHolderSpace g.toHolderSpace⟩

/-- Extended distance on `DomainHolderSpace` induced from `TauCeti.HolderSpace`. -/
instance instEDist : EDist (DomainHolderSpace α s E) :=
  ⟨fun f g ↦ edist f.toHolderSpace g.toHolderSpace⟩

/-- The norm on `DomainHolderSpace` agrees with the norm on `TauCeti.HolderSpace`. -/
@[simp, grind =]
theorem norm_toHolderSpace (f : DomainHolderSpace α s E) : ‖f.toHolderSpace‖ = ‖f‖ := rfl

/-- Explicit formula for the norm on `DomainHolderSpace` as supremum norm plus Hölder seminorm. -/
theorem norm_eq (f : DomainHolderSpace α s E) :
    ‖f‖ = ‖f.toHolderSpace.toBoundedContinuousFunction‖ + (nnHolderNorm α (f : s → E) : ℝ) := by
  change ‖f.toHolderSpace‖ = _
  rw [TauCeti.HolderSpace.norm_def, TauCeti.HolderSpace.coe_toBoundedContinuousFunction]; rfl

/-- Normed additive commutative group structure on `DomainHolderSpace`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DomainHolderSpace α s E) where
  dist_self f := dist_self f.toHolderSpace
  dist_comm f g := dist_comm f.toHolderSpace g.toHolderSpace
  dist_triangle f g h := dist_triangle f.toHolderSpace g.toHolderSpace h.toHolderSpace
  edist_dist f g := edist_dist f.toHolderSpace g.toHolderSpace
  eq_of_dist_eq_zero h := toHolderSpace_injective (eq_of_dist_eq_zero h)
  dist_eq f g := NormedAddCommGroup.dist_eq f.toHolderSpace g.toHolderSpace

/-- Real normed vector space structure on `DomainHolderSpace`. -/
instance instNormedSpace : NormedSpace ℝ (DomainHolderSpace α s E) where
  norm_smul_le c f := norm_smul_le c f.toHolderSpace

/-- Canonical linear isometry equivalence between `DomainHolderSpace α s E` and
`TauCeti.HolderSpace α s E`. -/
def toHolderSpaceLIE : DomainHolderSpace α s E ≃ₗᵢ[ℝ] TauCeti.HolderSpace α s E where
  toFun := toHolderSpace
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Evaluation of `toHolderSpaceLIE`. -/
@[simp, grind =]
theorem toHolderSpaceLIE_apply (f : DomainHolderSpace α s E) :
    toHolderSpaceLIE f = f.toHolderSpace := by rfl

/-- Evaluation of `toHolderSpaceLIE.symm`. -/
@[simp, grind =]
theorem toHolderSpaceLIE_symm_apply (f : TauCeti.HolderSpace α s E) :
    toHolderSpaceLIE.symm f = ⟨f⟩ := by rfl

/-- Completeness of `DomainHolderSpace α s E` whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (DomainHolderSpace α s E) :=
  (toHolderSpaceLIE (α := α) (s := s) (E := E)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Construct an element of `DomainHolderSpace α s E` from a bounded, continuous, `α`-Hölder
function `f : X → E` on `s`. -/
def ofMemHolderOn {f : X → E} (hf : MemHolderOn α s f) (hcont : ContinuousOn f s) :
    DomainHolderSpace α s E :=
  ⟨TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup (s.domRestrict f) hcont.domRestrict
      (supNormOn s f) (fun x ↦ norm_apply_le_supNormOn hf.1 x.2))
    ((memHolder_domRestrict_iff α s f).mpr hf.2)⟩

/-- Pointwise evaluation of `ofMemHolderOn`. -/
@[simp, grind =]
theorem ofMemHolderOn_apply {f : X → E} (hf : MemHolderOn α s f) (hcont : ContinuousOn f s)
    (x : s) : ofMemHolderOn hf hcont x = f x := by
  rw [← coe_toHolderSpace]
  exact TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- Construct an element of `DomainHolderSpace α s E` from `MemHolderOn α s f` for `0 < α`,
deriving continuity automatically. -/
def ofMemHolderOnPos {f : X → E} (hα : 0 < α) (hf : MemHolderOn α s f) :
    DomainHolderSpace α s E :=
  ofMemHolderOn hf (hf.continuousOn hα)

/-- Pointwise evaluation of `ofMemHolderOnPos`. -/
@[simp, grind =]
theorem ofMemHolderOnPos_apply {f : X → E} (hα : 0 < α) (hf : MemHolderOn α s f) (x : s) :
    ofMemHolderOnPos hα hf x = f x :=
  ofMemHolderOn_apply hf (hf.continuousOn hα) x

/-- The norm of `ofMemHolderOn hf hcont` equals the explicit `holderNormOn α s f`. -/
theorem norm_ofMemHolderOn_eq_holderNormOn {f : X → E} (hf : MemHolderOn α s f)
    (hcont : ContinuousOn f s) :
    ‖ofMemHolderOn hf hcont‖ = holderNormOn α s f := by
  rw [norm_eq, holderNormOn_def, holderSeminormOn_eq_nnHolderNorm]
  have hsup : ‖(ofMemHolderOn hf hcont).toHolderSpace.toBoundedContinuousFunction‖ =
      supNormOn s f := by
    apply le_antisymm
    · refine (BoundedContinuousFunction.norm_le (supNormOn_nonneg s f)).mpr fun x ↦ ?_
      rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply, coe_toHolderSpace,
        ofMemHolderOn_apply]
      exact norm_apply_le_supNormOn hf.1 x.2
    · refine supNormOn_le (norm_nonneg _) fun x hx ↦ ?_
      have hle :=
        (ofMemHolderOn hf hcont).toHolderSpace.toBoundedContinuousFunction.norm_coe_le_norm
          ⟨x, hx⟩
      rwa [TauCeti.HolderSpace.toBoundedContinuousFunction_apply, coe_toHolderSpace,
        ofMemHolderOn_apply] at hle
  have hfn : ((ofMemHolderOn hf hcont : DomainHolderSpace α s E) : s → E) = s.domRestrict f := by
    funext x
    exact ofMemHolderOn_apply hf hcont x
  rw [hsup, hfn]

/-- The norm of `ofMemHolderOnPos hα hf` equals the explicit `holderNormOn α s f`. -/
theorem norm_ofMemHolderOnPos_eq_holderNormOn {f : X → E} (hα : 0 < α) (hf : MemHolderOn α s f) :
    ‖ofMemHolderOnPos hα hf‖ = holderNormOn α s f :=
  norm_ofMemHolderOn_eq_holderNormOn hf (hf.continuousOn hα)

private theorem boundedSpace_of_isBounded {s : Set X} (hs : Bornology.IsBounded s) :
    BoundedSpace s := by
  rw [← Bornology.isBounded_univ, Metric.isBounded_iff]
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hs
  exact ⟨C, fun x _ y _ ↦ hC x.2 y.2⟩

/-- The bounded linear inclusion `C^{0,β}(s, E) →L[ℝ] C^{0,α}(s, E)` for `α ≤ β` on a bounded
domain `s`. -/
def inclusionL (hs : Bornology.IsBounded s) (hαβ : α ≤ β) :
    DomainHolderSpace β s E →L[ℝ] DomainHolderSpace α s E :=
  let _ : BoundedSpace s := boundedSpace_of_isBounded hs
  (toHolderSpaceLIE.symm.toLinearIsometry.toContinuousLinearMap.comp
    (TauCeti.HolderSpace.inclusionL hαβ)).comp
    toHolderSpaceLIE.toLinearIsometry.toContinuousLinearMap

/-- Pointwise evaluation of `inclusionL`. -/
@[simp, grind =]
theorem inclusionL_apply (hs : Bornology.IsBounded s) (hαβ : α ≤ β)
    (f : DomainHolderSpace β s E) (x : s) :
    inclusionL hs hαβ f x = f x := by
  let _ : BoundedSpace s := boundedSpace_of_isBounded hs
  dsimp only [inclusionL, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    toHolderSpaceLIE_apply, toHolderSpaceLIE_symm_apply, mk_apply]
  exact TauCeti.HolderSpace.inclusionL_apply hαβ f.toHolderSpace x

private theorem diam_univ_subtype (s : Set X) :
    Metric.diam (Set.univ : Set s) = Metric.diam s := by
  have hiso : Isometry ((↑) : s → X) := fun _ _ ↦ rfl
  calc Metric.diam (Set.univ : Set s)
      = Metric.diam (((↑) : s → X) '' (Set.univ : Set s)) := (hiso.diam_image _).symm
    _ = Metric.diam s := by simp

/-- Operator norm bound for the domain Hölder inclusion `inclusionL`. -/
theorem norm_inclusionL_le (hs : Bornology.IsBounded s) (hαβ : α ≤ β) :
    ‖inclusionL (E := E) hs hαβ‖ ≤ max 1 ((Metric.diam s) ^ ((β : ℝ) - α)) := by
  let _ : BoundedSpace s := boundedSpace_of_isBounded hs
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (le_max_left _ _)) fun f ↦ ?_
  have h1 := TauCeti.HolderSpace.norm_inclusionL_le (X := s) (Y := E) hαβ
  have h2 := ContinuousLinearMap.le_opNorm (TauCeti.HolderSpace.inclusionL hαβ) f.toHolderSpace
  have hdiam : ((Metric.diam (Set.univ : Set s)).toNNReal : ℝ) = Metric.diam s := by
    rw [diam_univ_subtype, Real.coe_toNNReal _ Metric.diam_nonneg]
  rw [hdiam] at h1
  have hnorm : ‖inclusionL hs hαβ f‖ =
      ‖TauCeti.HolderSpace.inclusionL hαβ f.toHolderSpace‖ := by
    dsimp only [inclusionL, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      toHolderSpaceLIE_apply, toHolderSpaceLIE_symm_apply]
    rfl
  rw [hnorm]
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg f))

/-- Continuous linear embedding `C^{0,β}(K, E) →L[ℝ] C(K, E)` on a compact set `K`. -/
def toContinuousMapL {K : Set X} (hK : IsCompact K) :
    DomainHolderSpace β K E →L[ℝ] C(K, E) :=
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e := (ContinuousMap.linearIsometryBoundedOfCompact K E ℝ).symm
  (e.toLinearIsometry.toContinuousLinearMap.comp
    TauCeti.HolderSpace.toBoundedContinuousFunctionCLM).comp
    toHolderSpaceLIE.toLinearIsometry.toContinuousLinearMap

/-- Pointwise evaluation of `toContinuousMapL`. -/
@[simp, grind =]
theorem toContinuousMapL_apply {K : Set X} (hK : IsCompact K)
    (f : DomainHolderSpace β K E) (x : K) :
    toContinuousMapL hK f x = f x := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only [toContinuousMapL, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    toHolderSpaceLIE_apply]
  rw [TauCeti.HolderSpace.toBoundedContinuousFunctionCLM_apply,
    ContinuousMap.linearIsometryBoundedOfCompact_symm_apply]
  exact TauCeti.HolderSpace.toBoundedContinuousFunction_apply f.toHolderSpace x

/-- Compactness of the embedding `C^{0,β}(K, E) →L[ℝ] C(K, E)` for `0 < β` on a compact set `K`
with proper codomain `E`. -/
theorem isCompactOperator_toContinuousMapL {K : Set X} (hK : IsCompact K) [ProperSpace E]
    (hβ : 0 < β) :
    IsCompactOperator (toContinuousMapL hK (β := β) (E := E)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e := (ContinuousMap.linearIsometryBoundedOfCompact K E ℝ).symm
  have hcomp_inc : IsCompactOperator
      (TauCeti.HolderSpace.inclusionL (X := K) (Y := E) (β := 0) (α := β) hβ.le) :=
    TauCeti.HolderSpace.isCompactOperator_inclusionL hβ
  have hstep1 : IsCompactOperator
      (TauCeti.HolderSpace.inclusionL (X := K) (Y := E) (β := 0) (α := β) hβ.le ∘
        toHolderSpaceLIE.toLinearIsometry.toContinuousLinearMap) :=
    hcomp_inc.comp_clm toHolderSpaceLIE.toLinearIsometry.toContinuousLinearMap
  have hcont : Continuous
      (e.toLinearIsometry.toContinuousLinearMap.comp
        (TauCeti.HolderSpace.toBoundedContinuousFunctionCLM (α := 0) (X := K) (Y := E))) :=
    ContinuousLinearMap.continuous _
  have hstep2 := hstep1.continuous_comp hcont
  have hfun : (toContinuousMapL hK (β := β) (E := E) : DomainHolderSpace β K E → C(K, E)) =
      (e.toLinearIsometry.toContinuousLinearMap.comp
        (TauCeti.HolderSpace.toBoundedContinuousFunctionCLM (α := 0) (X := K) (Y := E))) ∘
      (TauCeti.HolderSpace.inclusionL (X := K) (Y := E) (β := 0) (α := β) hβ.le ∘
        toHolderSpaceLIE.toLinearIsometry.toContinuousLinearMap) := by
    funext f
    ext x
    rw [toContinuousMapL_apply]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      toHolderSpaceLIE_apply, TauCeti.HolderSpace.toBoundedContinuousFunctionCLM_apply, e,
      ContinuousMap.linearIsometryBoundedOfCompact_symm_apply]
    rw [BoundedContinuousFunction.coe_toContinuousMap,
      TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
      TauCeti.HolderSpace.inclusionL_apply, coe_toHolderSpace]
  rw [hfun]
  exact hstep2

private theorem isClosed_image_closedBall_toContinuousMap {K : Set X} (hK : IsCompact K)
    (R : ℝ) :
    IsClosed ((toContinuousMapL hK (β := β) (E := E)) ''
      Metric.closedBall (0 : DomainHolderSpace β K E) R) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [← isSeqClosed_iff_isClosed]
  intro u g hu hlim
  choose f hfR hfu using hu
  have hf_norm : ∀ n, ‖f n‖ ≤ R := fun n ↦ mem_closedBall_zero_iff.mp (hfR n)
  let e : C(K, E) ≃ₗᵢ[ℝ] (K →ᵇ E) := ContinuousMap.linearIsometryBoundedOfCompact K E ℝ
  have hbcf_eq : ∀ n, e (u n) = (f n).toHolderSpace.toBoundedContinuousFunction := by
    intro n
    rw [← hfu n]
    ext x
    change toContinuousMapL hK (f n) x = _
    rw [toContinuousMapL_apply, TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
      coe_toHolderSpace]
  have hlim_bcf : Tendsto (fun n ↦ (f n).toHolderSpace.toBoundedContinuousFunction) atTop
      (𝓝 (e g)) := by
    have hcomp : (fun n ↦ (f n).toHolderSpace.toBoundedContinuousFunction) = e ∘ u :=
      funext fun n ↦ (hbcf_eq n).symm
    rw [hcomp]
    exact e.continuous.continuousAt.tendsto.comp hlim
  have hlim_norm : Tendsto (fun n ↦ ‖(f n).toHolderSpace.toBoundedContinuousFunction‖) atTop
      (𝓝 ‖e g‖) :=
    hlim_bcf.norm
  have hsup_le_R : ‖e g‖ ≤ R :=
    le_of_tendsto hlim_norm (Eventually.of_forall fun n ↦
      (TauCeti.HolderSpace.norm_toBoundedContinuousFunction_le (f n).toHolderSpace).trans
        (hf_norm n))
  have hrem_nonneg : 0 ≤ R - ‖e g‖ := sub_nonneg.mpr hsup_le_R
  have hhold : HolderWith (R - ‖e g‖).toNNReal β (e g : K → E) := by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
    rw [Real.coe_toNNReal _ hrem_nonneg]
    have hptx : Tendsto (fun n ↦ (f n) x) atTop (𝓝 ((e g) x)) := by
      have h := (BoundedContinuousFunction.evalCLM ℝ x (β := E)).continuous.continuousAt
        |>.tendsto.comp hlim_bcf
      refine h.congr fun n ↦ ?_
      change (f n).toHolderSpace.toBoundedContinuousFunction x = (f n) x
      exact TauCeti.HolderSpace.toBoundedContinuousFunction_apply (f n).toHolderSpace x
    have hpty : Tendsto (fun n ↦ (f n) y) atTop (𝓝 ((e g) y)) := by
      have h := (BoundedContinuousFunction.evalCLM ℝ y (β := E)).continuous.continuousAt
        |>.tendsto.comp hlim_bcf
      refine h.congr fun n ↦ ?_
      change (f n).toHolderSpace.toBoundedContinuousFunction y = (f n) y
      exact TauCeti.HolderSpace.toBoundedContinuousFunction_apply (f n).toHolderSpace y
    have hdist_lim : Tendsto (fun n ↦ dist ((f n) x) ((f n) y)) atTop
        (𝓝 (dist ((e g) x) ((e g) y))) :=
      hptx.dist hpty
    have hrhs_lim : Tendsto
        (fun n ↦ (R - ‖(f n).toHolderSpace.toBoundedContinuousFunction‖) * dist x y ^ (β : ℝ))
        atTop (𝓝 ((R - ‖e g‖) * dist x y ^ (β : ℝ))) :=
      (tendsto_const_nhds.sub hlim_norm).mul_const _
    refine le_of_tendsto_of_tendsto hdist_lim hrhs_lim (Eventually.of_forall fun n ↦ ?_)
    have hnn : (nnHolderNorm β ((f n) : K → E) : ℝ) ≤
        R - ‖(f n).toHolderSpace.toBoundedContinuousFunction‖ := by
      have hn := hf_norm n
      rw [norm_eq] at hn
      linarith
    have hfn := (f n).toHolderSpace.holderWith.dist_le x y
    exact hfn.trans (mul_le_mul_of_nonneg_right hnn (Real.rpow_nonneg dist_nonneg _))
  let gH : DomainHolderSpace β K E :=
    ⟨TauCeti.HolderSpace.ofBoundedContinuousFunction (e g) hhold.memHolder⟩
  refine ⟨gH, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_eq]
    have hgH_fun : (gH : K → E) = (e g : K → E) := by
      funext x
      exact TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x
    have hnn_le : (nnHolderNorm β (gH : K → E) : ℝ) ≤ R - ‖e g‖ := by
      rw [hgH_fun]
      have : nnHolderNorm β (e g : K → E) ≤ (R - ‖e g‖).toNNReal := hhold.nnholderNorm_le
      calc (nnHolderNorm β (e g : K → E) : ℝ)
          ≤ ((R - ‖e g‖).toNNReal : ℝ) := by exact_mod_cast this
        _ = R - ‖e g‖ := Real.coe_toNNReal _ hrem_nonneg
    have hbcf_gH : gH.toHolderSpace.toBoundedContinuousFunction = e g :=
      TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction _ _
    rw [hbcf_gH]
    linarith
  · ext x
    rw [toContinuousMapL_apply]
    exact TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- On a compact set `K` with proper codomain `E`, the image of any closed ball of
`DomainHolderSpace β K E` (`0 < β`) in `C(K, E)` is compact. -/
theorem isCompact_image_closedBall_toContinuousMap {K : Set X} (hK : IsCompact K) [ProperSpace E]
    (hβ : 0 < β) (R : ℝ) :
    IsCompact ((toContinuousMapL hK (β := β) (E := E)) ''
      Metric.closedBall (0 : DomainHolderSpace β K E) R) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcl : IsCompact (closure ((toContinuousMapL hK (β := β) (E := E)) ''
      Metric.closedBall (0 : DomainHolderSpace β K E) R)) :=
    (isCompactOperator_toContinuousMapL hK hβ).isCompact_closure_image_closedBall R
  rwa [(isClosed_image_closedBall_toContinuousMap hK R).closure_eq] at hcl

/-- Compactness of the Hölder inclusion `C^{0,β}(K, E) →L[ℝ] C^{0,α}(K, E)` for `α < β` on a
compact set `K` with proper codomain `E`. -/
theorem isCompactOperator_inclusionL {K : Set X} (hK : IsCompact K) [ProperSpace E]
    (hαβ : α < β) :
    IsCompactOperator (inclusionL hK.isBounded hαβ.le (E := E)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcomp : IsCompactOperator
      (TauCeti.HolderSpace.inclusionL (X := K) (Y := E) hαβ.le) :=
    TauCeti.HolderSpace.isCompactOperator_inclusionL hαβ
  have h1 := hcomp.comp_clm toHolderSpaceLIE.toLinearIsometry.toContinuousLinearMap
  have h2 := h1.continuous_comp toHolderSpaceLIE.symm.continuous
  have hfun : (inclusionL hK.isBounded hαβ.le (E := E) :
      DomainHolderSpace β K E → DomainHolderSpace α K E) =
      toHolderSpaceLIE.symm ∘
        (TauCeti.HolderSpace.inclusionL (X := K) (Y := E) hαβ.le ∘
          toHolderSpaceLIE.toLinearIsometry.toContinuousLinearMap) := by
    funext f
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [inclusionL_apply]
    simp only [Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, toHolderSpaceLIE_apply,
      toHolderSpaceLIE_symm_apply, mk_apply]
    exact (TauCeti.HolderSpace.inclusionL_apply hαβ.le f.toHolderSpace x).symm
  rw [hfun]
  exact h2

end NormedSpaceStructure

section BanachAlgebraStructure

variable {α : ℝ≥0} {X A : Type*} [MetricSpace X] [NormedRing A] [NormedAlgebra ℝ A] {s : Set X}

/-- Pointwise multiplication on `DomainHolderSpace`. -/
instance instMul : Mul (DomainHolderSpace α s A) := ⟨fun f g ↦ ⟨f.toHolderSpace * g.toHolderSpace⟩⟩

/-- Multiplicative identity (constant `1`) in `DomainHolderSpace`. -/
instance instOne : One (DomainHolderSpace α s A) := ⟨⟨1⟩⟩

/-- Natural-number cast into `DomainHolderSpace`. -/
instance instNatCast : NatCast (DomainHolderSpace α s A) :=
  ⟨fun n ↦ ⟨(n : TauCeti.HolderSpace α s A)⟩⟩

/-- Integer cast into `DomainHolderSpace`. -/
instance instIntCast : IntCast (DomainHolderSpace α s A) :=
  ⟨fun n ↦ ⟨(n : TauCeti.HolderSpace α s A)⟩⟩

/-- Pointwise natural-number power in `DomainHolderSpace`. -/
instance instPow : Pow (DomainHolderSpace α s A) ℕ := ⟨fun f n ↦ ⟨f.toHolderSpace ^ n⟩⟩

/-- Projection `toHolderSpace` preserves multiplication. -/
@[simp, grind =]
theorem toHolderSpace_mul (f g : DomainHolderSpace α s A) :
    (f * g).toHolderSpace = f.toHolderSpace * g.toHolderSpace := rfl

/-- Projection `toHolderSpace` preserves `1`. -/
@[simp, grind =]
theorem toHolderSpace_one : (1 : DomainHolderSpace α s A).toHolderSpace = 1 := rfl

/-- Pointwise evaluation of `f * g` in `DomainHolderSpace`. -/
@[simp, grind =]
theorem mul_apply (f g : DomainHolderSpace α s A) (x : s) : (f * g) x = f x * g x :=
  TauCeti.HolderSpace.mul_apply f.toHolderSpace g.toHolderSpace x

/-- Pointwise evaluation of `1` in `DomainHolderSpace`. -/
@[simp, grind =]
theorem one_apply (x : s) : (1 : DomainHolderSpace α s A) x = 1 :=
  TauCeti.HolderSpace.one_apply x

/-- Ring structure on `DomainHolderSpace`. -/
instance instRing : Ring (DomainHolderSpace α s A) where
  mul_assoc _ _ _ := toHolderSpace_injective (mul_assoc _ _ _)
  zero_mul _ := toHolderSpace_injective (zero_mul _)
  mul_zero _ := toHolderSpace_injective (mul_zero _)
  left_distrib _ _ _ := toHolderSpace_injective (left_distrib _ _ _)
  right_distrib _ _ _ := toHolderSpace_injective (right_distrib _ _ _)
  one_mul _ := toHolderSpace_injective (one_mul _)
  mul_one _ := toHolderSpace_injective (mul_one _)
  natCast_zero := toHolderSpace_injective Nat.cast_zero
  natCast_succ n := toHolderSpace_injective (Nat.cast_succ n)
  intCast_ofNat n := toHolderSpace_injective (Int.cast_natCast n)
  intCast_negSucc n := toHolderSpace_injective (Int.cast_negSucc n)
  npow n f := f ^ n
  npow_zero _ := toHolderSpace_injective (pow_zero _)
  npow_succ _ _ := toHolderSpace_injective (pow_succ _ _)

/-- Normed ring structure on `DomainHolderSpace`. -/
instance instNormedRing : NormedRing (DomainHolderSpace α s A) where
  toRing := instRing
  toMetricSpace := instNormedAddCommGroup.toMetricSpace
  dist_eq f g := NormedAddCommGroup.dist_eq f g
  norm_mul_le f g := norm_mul_le f.toHolderSpace g.toHolderSpace

/-- Real algebra structure on `DomainHolderSpace`. -/
instance instAlgebra : Algebra ℝ (DomainHolderSpace α s A) where
  algebraMap :=
    { toFun c := ⟨algebraMap ℝ (TauCeti.HolderSpace α s A) c⟩
      map_one' := toHolderSpace_injective (map_one _)
      map_mul' _ _ := toHolderSpace_injective (map_mul _ _ _)
      map_zero' := toHolderSpace_injective (map_zero _)
      map_add' _ _ := toHolderSpace_injective (map_add _ _ _) }
  commutes' c f := toHolderSpace_injective (Algebra.commutes c f.toHolderSpace)
  smul_def' c f := toHolderSpace_injective (Algebra.smul_def c f.toHolderSpace)

/-- Real normed algebra structure on `DomainHolderSpace`. -/
instance instNormedAlgebra : NormedAlgebra ℝ (DomainHolderSpace α s A) where
  norm_smul_le c f := norm_smul_le c f

end BanachAlgebraStructure

section CommBanachAlgebraStructure

variable {α : ℝ≥0} {X A : Type*} [MetricSpace X] [NormedCommRing A] [NormedAlgebra ℝ A] {s : Set X}

/-- Commutative normed ring structure on `DomainHolderSpace`. -/
instance instNormedCommRing : NormedCommRing (DomainHolderSpace α s A) where
  toNormedRing := instNormedRing
  mul_comm f g := toHolderSpace_injective (mul_comm f.toHolderSpace g.toHolderSpace)

end CommBanachAlgebraStructure

end DomainHolderSpace

/-! ### Section 4: Higher-Order `C^{k,α}(Ω)` Predicate & Norm -/

section HigherOrder

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate asserting that `f : X → E` lies in `C^{k,α}(Ω)`: `f` is `k`-times continuously
differentiable on `Ω`, every `j`-th iterated Fréchet derivative (`0 ≤ j ≤ k`) is bounded on `Ω`,
and the `k`-th derivative is `α`-Hölder on `Ω`. -/
def MemCkHolderOn (k : ℕ) (α : ℝ≥0) (Ω : Set X) (f : X → E) : Prop :=
  ContDiffOn ℝ k f Ω ∧
    (∀ j ≤ k, ∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDerivWithin ℝ j f Ω x‖ ≤ M) ∧
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ k f Ω) Ω

/-- Definitional unfolding of `MemCkHolderOn`. -/
theorem memCkHolderOn_def (k : ℕ) (α : ℝ≥0) (Ω : Set X) (f : X → E) :
    MemCkHolderOn k α Ω f =
      (ContDiffOn ℝ k f Ω ∧
        (∀ j ≤ k, ∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDerivWithin ℝ j f Ω x‖ ≤ M) ∧
        ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ k f Ω) Ω) := by
  rfl

/-- Equivalence form of `MemCkHolderOn`. -/
theorem memCkHolderOn_iff (k : ℕ) (α : ℝ≥0) (Ω : Set X) (f : X → E) :
    MemCkHolderOn k α Ω f ↔
      ContDiffOn ℝ k f Ω ∧
        (∀ j ≤ k, ∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDerivWithin ℝ j f Ω x‖ ≤ M) ∧
        ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ k f Ω) Ω := by
  rfl

/-- The explicit `C^{k,α}(Ω)` norm of `f : X → E`, summing the domain supremum norms of all
iterated Fréchet derivatives up to order `k` plus the `α`-Hölder seminorm of order `k`. -/
def ckHolderNormOn (k : ℕ) (α : ℝ≥0) (Ω : Set X) (f : X → E) : ℝ :=
  (∑ j : Fin (k + 1), supNormOn Ω (iteratedFDerivWithin ℝ j f Ω)) +
    holderSeminormOn α Ω (iteratedFDerivWithin ℝ k f Ω)

/-- Definitional unfolding of `ckHolderNormOn`. -/
theorem ckHolderNormOn_def (k : ℕ) (α : ℝ≥0) (Ω : Set X) (f : X → E) :
    ckHolderNormOn k α Ω f =
      (∑ j : Fin (k + 1), supNormOn Ω (iteratedFDerivWithin ℝ j f Ω)) +
        holderSeminormOn α Ω (iteratedFDerivWithin ℝ k f Ω) := by
  rfl

/-- The higher-order domain Hölder norm is always nonnegative. -/
theorem ckHolderNormOn_nonneg (k : ℕ) (α : ℝ≥0) (Ω : Set X) (f : X → E) :
    0 ≤ ckHolderNormOn k α Ω f :=
  add_nonneg
    (Finset.sum_nonneg fun j _ ↦ supNormOn_nonneg Ω (iteratedFDerivWithin ℝ j f Ω))
    (holderSeminormOn_nonneg α Ω (iteratedFDerivWithin ℝ k f Ω))

/-- At order `k = 0`, `MemCkHolderOn 0 α Ω f` is equivalent to
`MemHolderOn α Ω f ∧ ContinuousOn f Ω`. -/
theorem memCkHolderOn_zero_iff (α : ℝ≥0) (Ω : Set X) (f : X → E) :
    MemCkHolderOn 0 α Ω f ↔ MemHolderOn α Ω f ∧ ContinuousOn f Ω := by
  have hdist : ∀ x y : X,
      dist (iteratedFDerivWithin ℝ 0 f Ω x) (iteratedFDerivWithin ℝ 0 f Ω y) =
        dist (f x) (f y) := by
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have h0 : iteratedFDerivWithin ℝ 0 f Ω x - iteratedFDerivWithin ℝ 0 f Ω y =
        (continuousMultilinearCurryFin0 ℝ X E).symm (f x - f y) := by
      ext m
      simp [iteratedFDerivWithin_zero_apply]
    rw [h0, LinearIsometryEquiv.norm_map]
  constructor
  · rintro ⟨hcd, hbdd, C, hC⟩
    have hcont : ContinuousOn f Ω := by simpa [contDiffOn_zero] using hcd
    refine ⟨⟨?_, C, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩, hcont⟩
    · rcases hbdd 0 le_rfl with ⟨M, hM⟩
      exact ⟨M, fun x hx ↦ by simpa [norm_iteratedFDerivWithin_zero] using hM x hx⟩
    · rw [← hdist x y]
      exact (holderOnWith_iff_dist_le.mp hC) x hx y hy
  · rintro ⟨⟨⟨M, hM⟩, C, hC⟩, hcont⟩
    refine ⟨by simpa [contDiffOn_zero] using hcont, ?_, C,
      HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    · intro j hj
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact ⟨M, fun x hx ↦ by simpa [norm_iteratedFDerivWithin_zero] using hM x hx⟩
    · rw [hdist x y]
      exact (holderOnWith_iff_dist_le.mp hC) x hx y hy

/-- Closure of `MemCkHolderOn` under addition on a domain with `UniqueDiffOn ℝ Ω`. -/
theorem MemCkHolderOn.add {k : ℕ} {α : ℝ≥0} {Ω : Set X} {f g : X → E}
    (hu : UniqueDiffOn ℝ Ω) (hf : MemCkHolderOn k α Ω f) (hg : MemCkHolderOn k α Ω g) :
    MemCkHolderOn k α Ω (f + g) := by
  rcases hf with ⟨hfcd, hfbdd, Cf, hCf⟩
  rcases hg with ⟨hgcd, hgbdd, Cg, hCg⟩
  refine ⟨hfcd.add hgcd, ?_, Cf + Cg, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · intro j hj
    rcases hfbdd j hj with ⟨Mf, hMf⟩
    rcases hgbdd j hj with ⟨Mg, hMg⟩
    refine ⟨Mf + Mg, fun x hx ↦ ?_⟩
    have hfj : ContDiffWithinAt ℝ j f Ω x := (hfcd x hx).of_le (by exact_mod_cast hj)
    have hgj : ContDiffWithinAt ℝ j g Ω x := (hgcd x hx).of_le (by exact_mod_cast hj)
    rw [iteratedFDerivWithin_add_apply hfj hgj hu hx]
    exact (norm_add_le _ _).trans (add_le_add (hMf x hx) (hMg x hx))
  · rw [iteratedFDerivWithin_add_apply (hfcd x hx) (hgcd x hx) hu hx,
      iteratedFDerivWithin_add_apply (hfcd y hy) (hgcd y hy) hu hy]
    have hsum := (holderOnWith_iff_dist_le.mp (hCf.add hCg)) x hx y hy
    simpa [Pi.add_apply] using hsum

/-- Closure of `MemCkHolderOn` under real scalar multiplication on a domain with
`UniqueDiffOn ℝ Ω`. -/
theorem MemCkHolderOn.smul {k : ℕ} {α : ℝ≥0} {Ω : Set X} {f : X → E}
    (hu : UniqueDiffOn ℝ Ω) (c : ℝ) (hf : MemCkHolderOn k α Ω f) :
    MemCkHolderOn k α Ω (c • f) := by
  rcases hf with ⟨hfcd, hfbdd, C, hC⟩
  refine ⟨hfcd.const_smul c, ?_, ‖c‖₊ * C, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · intro j hj
    rcases hfbdd j hj with ⟨M, hM⟩
    refine ⟨|c| * max M 0, fun x hx ↦ ?_⟩
    have hfj : ContDiffWithinAt ℝ j f Ω x := (hfcd x hx).of_le (by exact_mod_cast hj)
    rw [iteratedFDerivWithin_const_smul_apply hfj hu hx, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left _ _)) (abs_nonneg c)
  · rw [iteratedFDerivWithin_const_smul_apply (hfcd x hx) hu hx,
      iteratedFDerivWithin_const_smul_apply (hfcd y hy) hu hy, dist_eq_norm, ← smul_sub,
      norm_smul, NNReal.coe_mul, coe_nnNorm, mul_assoc]
    have hxy := (holderOnWith_iff_dist_le.mp hC) x hx y hy
    rw [dist_eq_norm] at hxy
    exact mul_le_mul_of_nonneg_left hxy (norm_nonneg c)

/-- On a bounded domain `Ω`, `MemCkHolderOn k β Ω f` implies `MemCkHolderOn k α Ω f` for `α ≤ β`. -/
theorem MemCkHolderOn.of_le_exp {k : ℕ} {α β : ℝ≥0} {Ω : Set X} {f : X → E}
    (hΩ : Bornology.IsBounded Ω) (hαβ : α ≤ β) (hf : MemCkHolderOn k β Ω f) :
    MemCkHolderOn k α Ω f :=
  ⟨hf.1, hf.2.1, HolderOnWith.exists_holderOnWith_of_le hf.2.2 hαβ hΩ⟩

end HigherOrder

/-! ### Section 5: Non-Vacuity & Sharpness Witnesses -/

section Witnesses

private theorem sqrt_holderOnWith_unitInterval :
    HolderOnWith 1 (1 / 2) Real.sqrt (Set.Icc (0 : ℝ) 1) := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    show ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
  have hsq : |Real.sqrt x - Real.sqrt y| ^ 2 ≤ |x - y| := by
    rw [sq_abs]
    rcases le_total x y with hxy | hyx
    · have hle : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
      have hdiff : 0 ≤ Real.sqrt y - Real.sqrt x := sub_nonneg.mpr hle
      have hsum : Real.sqrt y - Real.sqrt x ≤ Real.sqrt y + Real.sqrt x := by
        linarith [Real.sqrt_nonneg x]
      have hprod : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
        nlinarith [Real.sq_sqrt hx.1, Real.sq_sqrt hy.1]
      rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      nlinarith [mul_le_mul_of_nonneg_left hsum hdiff]
    · have hle : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
      have hdiff : 0 ≤ Real.sqrt x - Real.sqrt y := sub_nonneg.mpr hle
      have hsum : Real.sqrt x - Real.sqrt y ≤ Real.sqrt x + Real.sqrt y := by
        linarith [Real.sqrt_nonneg y]
      have hprod : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
        nlinarith [Real.sq_sqrt hx.1, Real.sq_sqrt hy.1]
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      nlinarith [mul_le_mul_of_nonneg_left hsum hdiff]
  exact Real.le_sqrt_of_sq_le hsq

/-- Non-vacuity and exact norm computation: `Real.sqrt` lies in `C^{0, 1/2}([0, 1])` with exact
seminorm `1` and exact Hölder norm `2`. -/
theorem sqrt_memHolderOn_unitInterval :
    MemHolderOn (1 / 2) (Set.Icc (0 : ℝ) 1) Real.sqrt ∧
      holderSeminormOn (1 / 2) (Set.Icc (0 : ℝ) 1) Real.sqrt = 1 ∧
      holderNormOn (1 / 2) (Set.Icc (0 : ℝ) 1) Real.sqrt = 2 := by
  have hbdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖Real.sqrt x‖ ≤ M :=
    ⟨1, fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg x)]
      exact Real.sqrt_le_one.mpr hx.2⟩
  have hmem : MemHolderOn (1 / 2) (Set.Icc (0 : ℝ) 1) Real.sqrt :=
    ⟨hbdd, ⟨1, sqrt_holderOnWith_unitInterval⟩⟩
  have hsup : supNormOn (Set.Icc (0 : ℝ) 1) Real.sqrt = 1 := by
    apply le_antisymm
    · exact supNormOn_le zero_le_one fun x hx ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg x)]
        exact Real.sqrt_le_one.mpr hx.2
    · have h1 := norm_apply_le_supNormOn hbdd (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
      simpa using h1
  have hsemi : holderSeminormOn (1 / 2) (Set.Icc (0 : ℝ) 1) Real.sqrt = 1 := by
    apply le_antisymm
    · refine holderSeminormOn_le zero_le_one fun x hx y hy ↦ ?_
      have h := (holderOnWith_iff_dist_le.mp sqrt_holderOnWith_unitInterval) x hx y hy
      simpa [dist_eq_norm] using h
    · have h10 := norm_sub_le_holderSeminormOn_mul hmem.2
        (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
        (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
      simpa using h10
  refine ⟨hmem, hsemi, ?_⟩
  rw [holderNormOn_def, hsup, hsemi]
  norm_num

/-- Sharpness witness: `Real.sqrt` is not Lipschitz (`C^{0,1}`) on `[0, 1]`. -/
theorem not_memHolderOn_sqrt_one :
    ¬ MemHolderOn 1 (Set.Icc (0 : ℝ) 1) Real.sqrt := by
  rintro ⟨_, C, hC⟩
  set t : ℝ := 1 / ((C : ℝ) + 2) ^ 2
  have hc2 : (0 : ℝ) < (C : ℝ) + 2 := by positivity
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hc2)]
    nlinarith [NNReal.coe_nonneg C]
  have hmemt : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le⟩
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hle := (holderOnWith_iff_dist_le.mp hC) t hmemt 0 hmem0
  simp only [Real.sqrt_zero, Real.dist_eq, sub_zero, NNReal.coe_one, Real.rpow_one,
    abs_of_nonneg (Real.sqrt_nonneg t), abs_of_pos ht_pos] at hle
  have hsqrt : Real.sqrt t = 1 / ((C : ℝ) + 2) := by
    rw [show t = (1 / ((C : ℝ) + 2)) ^ 2 by simp only [t, one_div, inv_pow],
      Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hle
  have hmul : (1 / ((C : ℝ) + 2)) * ((C : ℝ) + 2) ^ 2 ≤
      ((C : ℝ) * t) * ((C : ℝ) + 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have h1 : (1 / ((C : ℝ) + 2)) * ((C : ℝ) + 2) ^ 2 = (C : ℝ) + 2 := by
    field_simp [hc2.ne']
  have h2 : ((C : ℝ) * t) * ((C : ℝ) + 2) ^ 2 = (C : ℝ) := by
    simp only [t]
    field_simp [hc2.ne']
  linarith

/-- Non-vacuity witness for higher-order spaces: `x ↦ x ^ 3` belongs to `C^{2, 1/2}((0, 1))`. -/
theorem cubic_memCkHolderOn_unitIoo :
    MemCkHolderOn 2 (1 / 2) (Set.Ioo (0 : ℝ) 1) (fun x : ℝ ↦ x ^ 3) := by
  set f : ℝ → ℝ := fun x ↦ x ^ 3
  have hf : ContDiff ℝ ∞ f := contDiff_id.pow 3
  refine ⟨hf.contDiffOn.of_le (by simp), ?_, ?_⟩
  · intro j _
    have hcont : Continuous (iteratedFDeriv ℝ j f) :=
      hf.continuous_iteratedFDeriv (m := j) (by simp)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨M, fun x hx ↦ ?_⟩
    rw [iteratedFDerivWithin_of_isOpen j isOpen_Ioo hx]
    exact hM x ⟨hx.1.le, hx.2.le⟩
  · set g := iteratedFDeriv ℝ 2 f
    have hg : ContDiff ℝ ∞ g := hf.iteratedFDeriv_right (by simp)
    have hcont_df : Continuous (fderiv ℝ g) :=
      hg.continuous_fderiv (by simp)
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_df.continuousOn
    have hlip : LipschitzOnWith (max L 0).toNNReal g (Set.Icc (0 : ℝ) 1) := by
      refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x _ ↦ hg.differentiable (by simp) x) fun x hx ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right L 0)]
      exact (hL x hx).trans (le_max_left L 0)
    have hhold1 : HolderOnWith (max L 0).toNNReal 1 g (Set.Icc (0 : ℝ) 1) :=
      hlip.holderOnWith
    obtain ⟨C, hC⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨_, hhold1⟩
      (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num) (isBounded_Icc (0 : ℝ) 1)
    refine ⟨C, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    rw [iteratedFDerivWithin_of_isOpen 2 isOpen_Ioo hx,
      iteratedFDerivWithin_of_isOpen 2 isOpen_Ioo hy]
    exact (holderOnWith_iff_dist_le.mp hC) x ⟨hx.1.le, hx.2.le⟩ y ⟨hy.1.le, hy.2.le⟩

end Witnesses

end DomainHolder
