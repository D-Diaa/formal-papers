module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.Cone.DualFinite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polyhedral Pointed Cones, Tangent Link Cones, and Recession-Covering Cone Complexes

This module develops the convex-geometric and linear-algebraic foundations of H-polyhedral pointed
cones (`PointedCone.IsHPolyhedral`), local tangent (star) link cones (`PointedCone.linkCone`),
Osserman–Payne positive recession-covering and pure weighted cone complexes
(`WeightedConeComplex.IsRecessionCoveringComplex`, `WeightedConeComplex.IsPureComplex`,
`WeightedConeComplex.IsPureRecessionCoveringComplex`), complex intersections, and local complex
links directly on Mathlib's canonical `PointedCone ℝ (Fin n → ℝ)` carrier:

1. **H-Polyhedral Pointed Cones, Minkowski–Weyl Duality, and Cone Dimension**:
   `PointedCone.IsHPolyhedral` (`C.DualFG LinearMap.id`), equivalences with finite dot-product
   half-space presentations (`PointedCone.isHPolyhedral_iff_exists_finset_dotProduct`) and conical
   finite generation `C.FG` via `TauCeti`'s Minkowski–Weyl theorem
   (`PointedCone.isHPolyhedral_iff_fg`),
   topological closedness (`PointedCone.IsHPolyhedral.isClosed`), closure under subspace cones
   (`PointedCone.isHPolyhedral_ofSubmodule`), binary infimum (`⊓`), and finite indexed infimum
   (`⨅`), and intrinsic linear span, dimension, and codimension (`PointedCone.coneSpan`,
   `PointedCone.coneDim`, `PointedCone.coneCodim`).
2. **Local Tangent (Star) Link Cones**:
   `PointedCone.linkCone C ω` with carrier $\{y \in \mathbb{R}^n \mid \exists c \ge 0,\;
   y + c \cdot \omega \in C\}$, containment $C \le C.\mathrm{linkCone}\,\omega$, apex identity
   $C.\mathrm{linkCone}\,0 = C$, span/dimension/codimension invariance when $\omega \in C$,
   positive radial-step characterization $y \in C.\mathrm{linkCone}\,\omega \iff \exists t > 0,\;
   \omega + t \cdot y \in C$ when $\omega \in C$, preservation of `IsHPolyhedral` when
   $\omega \in C$, and distribution over finite infima
   $(\bigsqcap_i C_i).\mathrm{linkCone}\,\omega =
   \bigsqcap_i (C_i.\mathrm{linkCone}\,\omega)$ when $\omega \in C_i$.
3. **Weighted Cone Complexes, Osserman–Payne Recession Covering, Intersections, and Links**:
   `WeightedConeComplex` (`cones` and `weight`), `support`, `supportSubspace`, `complexDim`,
   `complexCodim`, `IsRecessionCoveringComplex`, `IsPureComplex`, `IsPureRecessionCoveringComplex`,
   subspace complexes (`WeightedConeComplex.ofSubspace`), intersections (`interSubspace`, `inter`,
   `iInter`), fiber-weighted local tangent links (`complexLink`), and $2$D separation witnesses on
   $\mathbb{R}^2$ (`strictHalfspaceCone2D`, `coordLineSubspace2D`, `mixedDimComplex2D`).

## Main declarations

- `PointedCone.IsHPolyhedral`, `PointedCone.isHPolyhedral_iff_exists_finset_dotProduct`,
  `PointedCone.isHPolyhedral_iff_fg`, `PointedCone.IsHPolyhedral.isClosed`,
  `PointedCone.isHPolyhedral_ofSubmodule`, `PointedCone.IsHPolyhedral.inf`,
  `PointedCone.isHPolyhedral_iInf`: H-polyhedral pointed cones, Minkowski–Weyl and dot-product
  equivalences, closedness, and lattice closure
- `PointedCone.coneSpan`, `PointedCone.coneDim`, `PointedCone.coneCodim`: intrinsic linear span,
  cone dimension, and cone codimension in $\mathbb{R}^n$
- `PointedCone.linkCone`, `PointedCone.le_linkCone`, `PointedCone.linkCone_zero`,
  `PointedCone.coneSpan_linkCone_of_mem`, `PointedCone.mem_linkCone_iff_exists_pos`,
  `PointedCone.IsHPolyhedral.linkCone`, `PointedCone.linkCone_iInf`: local tangent link cones and
  their span, radial, polyhedrality, and finite-infimum properties
- `WeightedConeComplex`, `WeightedConeComplex.support`, `WeightedConeComplex.supportSubspace`,
  `WeightedConeComplex.complexDim`, `WeightedConeComplex.complexCodim`,
  `WeightedConeComplex.IsRecessionCoveringComplex`, `WeightedConeComplex.IsPureComplex`,
  `WeightedConeComplex.IsPureRecessionCoveringComplex`: weighted polyhedral cone complexes and
  Osserman–Payne recession-covering and purity predicates
- `WeightedConeComplex.ofSubspace`, `WeightedConeComplex.interSubspace`,
  `WeightedConeComplex.inter`, `WeightedConeComplex.iInter`, `WeightedConeComplex.complexLink`:
  subspace complexes, cone-complex intersections, and fiber-summed local complex links
- `PointedCone.strictHalfspaceCone2D`, `WeightedConeComplex.coordLineSubspace2D`,
  `WeightedConeComplex.mixedDimComplex2D`: $2$D non-vacuity and strict separation witnesses
-/

@[expose] public section

section HPolyhedralAndLinkCones

namespace PointedCone

variable {n : ℕ}

/-- A pointed cone $C \subseteq \mathbb{R}^n$ is *H-polyhedral* (`PointedCone.IsHPolyhedral`) if it
is dually finitely generated (`PointedCone.DualFG`) with respect to the evaluation pairing
`LinearMap.id`, i.e., cut out by finitely many closed linear half-spaces in $\mathbb{R}^n$. -/
def IsHPolyhedral (C : PointedCone ℝ (Fin n → ℝ)) : Prop :=
  C.DualFG (LinearMap.id : Module.Dual ℝ (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin n → ℝ))

/-- Definitional unfolding of `PointedCone.IsHPolyhedral`. -/
lemma isHPolyhedral_def (C : PointedCone ℝ (Fin n → ℝ)) :
    C.IsHPolyhedral =
      C.DualFG (LinearMap.id : Module.Dual ℝ (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin n → ℝ)) :=
  rfl

/-- Characterization of `PointedCone.IsHPolyhedral` via `PointedCone.DualFG`. -/
@[grind =]
lemma isHPolyhedral_iff {C : PointedCone ℝ (Fin n → ℝ)} :
    C.IsHPolyhedral ↔
      C.DualFG (LinearMap.id : Module.Dual ℝ (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin n → ℝ)) :=
  Iff.rfl

/-- Equivalence between `PointedCone.IsHPolyhedral` and finite dot-product half-space presentations
$C = \{x \in \mathbb{R}^n \mid \forall u \in U,\; 0 \le u \cdot x\}$. -/
theorem isHPolyhedral_iff_exists_finset_dotProduct (C : PointedCone ℝ (Fin n → ℝ)) :
    C.IsHPolyhedral ↔
      ∃ U : Finset (Fin n → ℝ), ∀ x : Fin n → ℝ, x ∈ C ↔ ∀ u ∈ U, 0 ≤ dotProduct u x := by
  classical
  rw [isHPolyhedral_iff]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s.image (dotProductEquiv ℝ (Fin n)).symm, fun x ↦ ?_⟩
    simp only [mem_dual, Finset.mem_coe, LinearMap.id_apply, Finset.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall_congr' fun φ ↦ imp_congr_right fun _ ↦ ?_
    have hφ := LinearEquiv.apply_symm_apply (dotProductEquiv ℝ (Fin n)) φ
    have hx := DFunLike.congr_fun hφ x
    simpa only [dotProductEquiv_apply_apply] using Iff.of_eq (congrArg (0 ≤ ·) hx.symm)
  · rintro ⟨U, hU⟩
    refine ⟨U.image (dotProductEquiv ℝ (Fin n)), ?_⟩
    ext x
    rw [hU x, mem_dual]
    simp only [Finset.mem_coe, Finset.mem_image, LinearMap.id_apply, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, dotProductEquiv_apply_apply]

/-- Minkowski–Weyl equivalence for pointed cones in $\mathbb{R}^n$: $C$ is H-polyhedral if and only
if $C$ is finitely generated as a conical hull (`C.FG`). -/
theorem isHPolyhedral_iff_fg (C : PointedCone ℝ (Fin n → ℝ)) :
    C.IsHPolyhedral ↔ C.FG :=
  PointedCone.fg_iff_dualFG.symm

/-- Every H-polyhedral pointed cone in $\mathbb{R}^n$ is topologically closed as a finite
intersection of closed linear half-spaces. -/
theorem IsHPolyhedral.isClosed {C : PointedCone ℝ (Fin n → ℝ)} (hC : C.IsHPolyhedral) :
    IsClosed (C : Set (Fin n → ℝ)) := by
  rcases (isHPolyhedral_iff_exists_finset_dotProduct C).mp hC with ⟨U, hU⟩
  have h_eq : (C : Set (Fin n → ℝ)) = ⋂ u ∈ U, {x : Fin n → ℝ | 0 ≤ dotProduct u x} := by
    ext x; simp [hU x]
  rw [h_eq]
  refine isClosed_biInter fun u _ ↦ isClosed_le continuous_const ?_
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

/-- The full ambient cone `⊤` in $\mathbb{R}^n$ is H-polyhedral. -/
@[simp]
lemma isHPolyhedral_top : (⊤ : PointedCone ℝ (Fin n → ℝ)).IsHPolyhedral :=
  DualFG.top

/-- Every linear subspace $L \le \mathbb{R}^n$ defines an H-polyhedral pointed cone via
`PointedCone.ofSubmodule`. -/
theorem isHPolyhedral_ofSubmodule (L : Submodule ℝ (Fin n → ℝ)) :
    (PointedCone.ofSubmodule L).IsHPolyhedral := by
  classical
  rw [isHPolyhedral_iff_fg]
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian L
  refine ⟨s ∪ s.image (-·), ?_⟩
  rw [Finset.coe_union, Finset.coe_image, Submodule.span_union, Set.image_neg_eq_neg, sup_comm,
    ← PointedCone.span_eq_hull_neg_sup_hull, hs]

/-- The zero pointed cone `⊥` in $\mathbb{R}^n$ is H-polyhedral. -/
@[simp]
lemma isHPolyhedral_bot : (⊥ : PointedCone ℝ (Fin n → ℝ)).IsHPolyhedral :=
  isHPolyhedral_ofSubmodule (⊥ : Submodule ℝ (Fin n → ℝ))

/-- Binary intersection `C₁ ⊓ C₂` of two H-polyhedral pointed cones is H-polyhedral. -/
theorem IsHPolyhedral.inf {C₁ C₂ : PointedCone ℝ (Fin n → ℝ)}
    (h₁ : C₁.IsHPolyhedral) (h₂ : C₂.IsHPolyhedral) : (C₁ ⊓ C₂).IsHPolyhedral :=
  DualFG.inf h₁ h₂

/-- Finite indexed infimum `⨅ i, C i` of H-polyhedral pointed cones is H-polyhedral. -/
theorem isHPolyhedral_iInf {ι : Type*} [Finite ι] {C : ι → PointedCone ℝ (Fin n → ℝ)}
    (hC : ∀ i, (C i).IsHPolyhedral) : (⨅ i, C i).IsHPolyhedral := by
  classical
  cases nonempty_fintype ι
  choose s hs using hC
  refine ⟨Finset.univ.biUnion s, ?_⟩
  ext x
  simp only [mem_dual, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
    LinearMap.id_apply, Submodule.mem_iInf, forall_exists_index]
  exact ⟨fun hx i ↦ by rw [← hs i, mem_dual]; exact fun φ hφ ↦ hx i (Finset.mem_coe.mp hφ),
    fun hx φ i hφ ↦ by
      have hi := hx i; rw [← hs i, mem_dual] at hi; exact hi (Finset.mem_coe.mpr hφ)⟩

/-- Intrinsic $\mathbb{R}$-linear span $\mathrm{span}_{\mathbb{R}}(C) \le \mathbb{R}^n$ of a pointed
cone $C$. -/
def coneSpan (C : PointedCone ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (C : Set (Fin n → ℝ))

/-- Definitional unfolding of `PointedCone.coneSpan` as `Submodule.span ℝ (C : Set _)`. -/
@[grind =]
lemma coneSpan_def (C : PointedCone ℝ (Fin n → ℝ)) :
    C.coneSpan = Submodule.span ℝ (C : Set (Fin n → ℝ)) := rfl

/-- Every pointed cone is a subset of its linear span `PointedCone.coneSpan`. -/
lemma subset_coneSpan (C : PointedCone ℝ (Fin n → ℝ)) :
    (C : Set (Fin n → ℝ)) ⊆ (C.coneSpan : Set (Fin n → ℝ)) := Submodule.subset_span

/-- Every pointed cone is contained in `PointedCone.ofSubmodule C.coneSpan`. -/
lemma le_coneSpan (C : PointedCone ℝ (Fin n → ℝ)) :
    C ≤ PointedCone.ofSubmodule C.coneSpan := Submodule.subset_span

/-- `PointedCone.coneSpan` is monotone with respect to cone inclusion. -/
lemma coneSpan_mono {C₁ C₂ : PointedCone ℝ (Fin n → ℝ)} (h : C₁ ≤ C₂) :
    C₁.coneSpan ≤ C₂.coneSpan := Submodule.span_mono h

/-- The linear span of a subspace cone `PointedCone.ofSubmodule L` is `L`. -/
@[simp, grind =]
lemma coneSpan_ofSubmodule (L : Submodule ℝ (Fin n → ℝ)) :
    (PointedCone.ofSubmodule L).coneSpan = L := Submodule.span_eq L

/-- The linear span of the zero cone `⊥` is `⊥`. -/
@[simp]
lemma coneSpan_bot : (⊥ : PointedCone ℝ (Fin n → ℝ)).coneSpan = ⊥ :=
  coneSpan_ofSubmodule ⊥

/-- The linear span of the full cone `⊤` is `⊤`. -/
@[simp]
lemma coneSpan_top : (⊤ : PointedCone ℝ (Fin n → ℝ)).coneSpan = ⊤ :=
  coneSpan_ofSubmodule ⊤

/-- The linear span of the intersection of two pointed cones in $\mathbb{R}^n$ is contained in the
intersection of their linear spans. -/
theorem coneSpan_inf_le (C₁ C₂ : PointedCone ℝ (Fin n → ℝ)) :
    (C₁ ⊓ C₂).coneSpan ≤ C₁.coneSpan ⊓ C₂.coneSpan :=
  le_inf (coneSpan_mono inf_le_left) (coneSpan_mono inf_le_right)

/-- The linear span of an indexed infimum of pointed cones in $\mathbb{R}^n$ is contained in the
infimum of their linear spans. -/
theorem coneSpan_iInf_le {ι : Sort*} (C : ι → PointedCone ℝ (Fin n → ℝ)) :
    (⨅ i, C i).coneSpan ≤ ⨅ i, (C i).coneSpan :=
  le_iInf fun i ↦ coneSpan_mono (iInf_le C i)

/-- Intrinsic linear dimension
$\dim(C) = \mathrm{finrank}_{\mathbb{R}}(\mathrm{span}_{\mathbb{R}}(C))$
of a pointed cone $C \subseteq \mathbb{R}^n$. -/
noncomputable def coneDim (C : PointedCone ℝ (Fin n → ℝ)) : ℕ :=
  Module.finrank ℝ C.coneSpan

/-- Definitional unfolding of `PointedCone.coneDim`. -/
@[grind =]
lemma coneDim_def (C : PointedCone ℝ (Fin n → ℝ)) : C.coneDim = Module.finrank ℝ C.coneSpan := rfl

/-- Intrinsic codimension $\mathrm{codim}(C) = n - \dim(C)$ of a pointed cone $C \subseteq
\mathbb{R}^n$. -/
noncomputable def coneCodim (C : PointedCone ℝ (Fin n → ℝ)) : ℕ :=
  n - C.coneDim

/-- Definitional unfolding of `PointedCone.coneCodim`. -/
@[grind =]
lemma coneCodim_def (C : PointedCone ℝ (Fin n → ℝ)) : C.coneCodim = n - C.coneDim := rfl

/-- Every pointed cone in $\mathbb{R}^n$ has dimension at most $n$. -/
lemma coneDim_le (C : PointedCone ℝ (Fin n → ℝ)) : C.coneDim ≤ n :=
  (Submodule.finrank_le C.coneSpan).trans (by simp)

/-- Dimension and codimension of a pointed cone in $\mathbb{R}^n$ sum to $n$. -/
lemma coneDim_add_coneCodim (C : PointedCone ℝ (Fin n → ℝ)) : C.coneDim + C.coneCodim = n :=
  Nat.add_sub_of_le C.coneDim_le

/-- Subtracting `C.coneCodim` from $n$ recovers `C.coneDim`. -/
lemma sub_coneCodim_eq_coneDim (C : PointedCone ℝ (Fin n → ℝ)) : n - C.coneCodim = C.coneDim :=
  Nat.sub_sub_self C.coneDim_le

/-- The cone dimension of `PointedCone.ofSubmodule L` equals `Module.finrank ℝ L`. -/
@[simp, grind =]
lemma coneDim_ofSubmodule (L : Submodule ℝ (Fin n → ℝ)) :
    (PointedCone.ofSubmodule L).coneDim = Module.finrank ℝ L := by
  rw [coneDim_def, coneSpan_ofSubmodule]

/-- The cone codimension of `PointedCone.ofSubmodule L` equals $n - \dim_{\mathbb{R}} L$. -/
@[simp, grind =]
lemma coneCodim_ofSubmodule (L : Submodule ℝ (Fin n → ℝ)) :
    (PointedCone.ofSubmodule L).coneCodim = n - Module.finrank ℝ L := by
  rw [coneCodim_def, coneDim_ofSubmodule]

/-- The zero cone `⊥` has cone dimension $0$. -/
@[simp]
lemma coneDim_bot : (⊥ : PointedCone ℝ (Fin n → ℝ)).coneDim = 0 := by
  rw [coneDim_def, coneSpan_bot, finrank_bot]

/-- The full cone `⊤` in $\mathbb{R}^n$ has cone dimension $n$. -/
@[simp]
lemma coneDim_top : (⊤ : PointedCone ℝ (Fin n → ℝ)).coneDim = n := by
  rw [coneDim_def, coneSpan_top, finrank_top, Module.finrank_fin_fun]

/-- Local tangent (star) link cone $\mathrm{link}_\omega(C) = \mathrm{cone}(C - \omega)$ of a
pointed cone $C \subseteq \mathbb{R}^n$ at $\omega \in \mathbb{R}^n$, with carrier
$\{y \in \mathbb{R}^n \mid \exists c \ge 0,\; y + c \cdot \omega \in C\}$. -/
def linkCone (C : PointedCone ℝ (Fin n → ℝ)) (ω : Fin n → ℝ) : PointedCone ℝ (Fin n → ℝ) where
  carrier := {y : Fin n → ℝ | ∃ c : ℝ, 0 ≤ c ∧ y + c • ω ∈ C}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' {y₁ y₂} := by
    rintro ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
    refine ⟨c₁ + c₂, add_nonneg hc₁ hc₂, ?_⟩
    have heq : (y₁ + y₂) + (c₁ + c₂) • ω = (y₁ + c₁ • ω) + (y₂ + c₂ • ω) := by
      rw [add_smul]; abel
    rw [heq]
    exact C.add_mem h₁ h₂
  smul_mem' r {y} := by
    rintro ⟨c, hc, hy⟩
    refine ⟨(r : ℝ) * c, mul_nonneg r.2 hc, ?_⟩
    have heq : r • y + ((r : ℝ) * c) • ω = (r : ℝ) • (y + c • ω) := by
      rw [← Nonneg.coe_smul, smul_add, mul_smul]
    rw [heq]
    exact PointedCone.smul_mem C r.2 hy

/-- Carrier set of `PointedCone.linkCone`. -/
lemma coe_linkCone (C : PointedCone ℝ (Fin n → ℝ)) (ω : Fin n → ℝ) :
    (C.linkCone ω : Set (Fin n → ℝ)) = {y : Fin n → ℝ | ∃ c : ℝ, 0 ≤ c ∧ y + c • ω ∈ C} := rfl

/-- Membership characterization for `PointedCone.linkCone`. -/
@[simp, grind =]
lemma mem_linkCone_iff {C : PointedCone ℝ (Fin n → ℝ)} {ω y : Fin n → ℝ} :
    y ∈ C.linkCone ω ↔ ∃ c : ℝ, 0 ≤ c ∧ y + c • ω ∈ C := Iff.rfl

/-- Every pointed cone $C$ is contained in its local tangent link cone $C.\mathrm{linkCone}\,\omega$
for every $\omega \in \mathbb{R}^n$. -/
theorem le_linkCone (C : PointedCone ℝ (Fin n → ℝ)) (ω : Fin n → ℝ) : C ≤ C.linkCone ω :=
  fun _ hy ↦ ⟨0, le_rfl, by simpa using hy⟩

/-- Taking the local tangent link cone at $\omega = 0$ recovers $C$. -/
@[simp, grind =]
theorem linkCone_zero (C : PointedCone ℝ (Fin n → ℝ)) : C.linkCone 0 = C := by
  ext y
  simp only [mem_linkCone_iff, smul_zero, add_zero]
  exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨0, le_rfl, hy⟩⟩

/-- Whenever $\omega \in C$, `coneSpan (C.linkCone ω)` equals `C.coneSpan`. -/
theorem coneSpan_linkCone_of_mem {C : PointedCone ℝ (Fin n → ℝ)} {ω : Fin n → ℝ} (hω : ω ∈ C) :
    (C.linkCone ω).coneSpan = C.coneSpan := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (coneSpan_mono (C.le_linkCone ω))
  rintro y ⟨c, _, hyc⟩
  have hz : y + c • ω ∈ C.coneSpan := C.subset_coneSpan hyc
  have hωs : c • ω ∈ C.coneSpan := C.coneSpan.smul_mem c (C.subset_coneSpan hω)
  have heq : y = (y + c • ω) - c • ω := by abel
  rw [heq]
  exact C.coneSpan.sub_mem hz hωs

/-- Whenever $\omega \in C$, `coneDim (C.linkCone ω)` equals `C.coneDim`. -/
theorem coneDim_linkCone_of_mem {C : PointedCone ℝ (Fin n → ℝ)} {ω : Fin n → ℝ} (hω : ω ∈ C) :
    (C.linkCone ω).coneDim = C.coneDim := by
  rw [coneDim_def, coneDim_def, coneSpan_linkCone_of_mem hω]

/-- Whenever $\omega \in C$, `coneCodim (C.linkCone ω)` equals `C.coneCodim`. -/
theorem coneCodim_linkCone_of_mem {C : PointedCone ℝ (Fin n → ℝ)} {ω : Fin n → ℝ} (hω : ω ∈ C) :
    (C.linkCone ω).coneCodim = C.coneCodim := by
  rw [coneCodim_def, coneCodim_def, coneDim_linkCone_of_mem hω]

/-- Radial positive-step characterization: when $\omega \in C$, $y \in C.\mathrm{linkCone}\,\omega$
if and only if $\omega + t \cdot y \in C$ for some $t > 0$. -/
theorem mem_linkCone_iff_exists_pos {C : PointedCone ℝ (Fin n → ℝ)} {ω : Fin n → ℝ} (hω : ω ∈ C)
    {y : Fin n → ℝ} :
    y ∈ C.linkCone ω ↔ ∃ t : ℝ, 0 < t ∧ ω + t • y ∈ C := by
  rw [mem_linkCone_iff]
  constructor
  · rintro ⟨c, hc, hyc⟩
    have hc1 : 0 < c + 1 := by linarith
    refine ⟨(c + 1)⁻¹, inv_pos.mpr hc1, ?_⟩
    have hsum : ω + (c + 1)⁻¹ • y = (c + 1)⁻¹ • (y + c • ω) + (c + 1)⁻¹ • ω := by
      have hne : c + 1 ≠ 0 := ne_of_gt hc1
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hne]; ring
    rw [hsum]
    exact C.add_mem (PointedCone.smul_mem C (inv_nonneg.mpr hc1.le) hyc)
      (PointedCone.smul_mem C (inv_nonneg.mpr hc1.le) hω)
  · rintro ⟨t, ht, hty⟩
    refine ⟨t⁻¹, inv_nonneg.mpr ht.le, ?_⟩
    have hsmul := PointedCone.smul_mem C (inv_nonneg.mpr ht.le) hty
    have heq : t⁻¹ • (ω + t • y) = y + t⁻¹ • ω := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul, add_comm]
    rwa [heq] at hsmul

/-- For any H-polyhedral pointed cone $C$ and $\omega \in C$, the local tangent link cone
$C.\mathrm{linkCone}\,\omega$ is H-polyhedral, cut out by the defining half-spaces of $C$ active
at $\omega$. -/
theorem IsHPolyhedral.linkCone {C : PointedCone ℝ (Fin n → ℝ)} (hC : C.IsHPolyhedral)
    {ω : Fin n → ℝ} (hω : ω ∈ C) : (C.linkCone ω).IsHPolyhedral := by
  classical
  rcases hC with ⟨s, rfl⟩
  let s₀ : Finset (Module.Dual ℝ (Fin n → ℝ)) := s.filter (fun φ ↦ φ ω = 0)
  refine ⟨s₀, ?_⟩
  ext y
  rw [mem_dual, mem_linkCone_iff]
  simp only [Finset.mem_coe, s₀, Finset.mem_filter, LinearMap.id_apply, and_imp]
  constructor
  · intro hy
    let c : ℝ := ∑ φ ∈ s, max 0 (-φ y / φ ω)
    refine ⟨c, Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _, ?_⟩
    rw [mem_dual]
    intro φ hφ
    rw [Finset.mem_coe] at hφ
    simp only [LinearMap.id_apply, map_add, map_smul, smul_eq_mul]
    have hφω_nonneg : 0 ≤ φ ω := mem_dual.mp hω (Finset.mem_coe.mpr hφ)
    by_cases h0 : φ ω = 0
    · rw [h0, mul_zero, add_zero]; exact hy hφ h0
    · have hφω_pos : 0 < φ ω := lt_of_le_of_ne hφω_nonneg (Ne.symm h0)
      have hdiv : -φ y / φ ω ≤ c :=
        (le_max_right 0 (-φ y / φ ω)).trans
          (Finset.single_le_sum (fun ψ _ ↦ le_max_left 0 (-ψ y / ψ ω)) hφ)
      have hmul : -φ y ≤ c * φ ω := (div_le_iff₀ hφω_pos).mp hdiv
      linarith
  · rintro ⟨c, _, hyc⟩ φ hφ h0
    have hval : 0 ≤ φ (y + c • ω) := mem_dual.mp hyc (Finset.mem_coe.mpr hφ)
    rwa [map_add, map_smul, smul_eq_mul, h0, mul_zero, add_zero] at hval

/-- Forming `linkCone` at $\omega$ distributes over binary cone intersection when $\omega \in C_1$
and $\omega \in C_2$. -/
theorem linkCone_inf {C₁ C₂ : PointedCone ℝ (Fin n → ℝ)} {ω : Fin n → ℝ}
    (hω₁ : ω ∈ C₁) (hω₂ : ω ∈ C₂) :
    (C₁ ⊓ C₂).linkCone ω = C₁.linkCone ω ⊓ C₂.linkCone ω := by
  ext y
  simp only [mem_linkCone_iff, Submodule.mem_inf]
  refine ⟨fun ⟨c, hc, hy₁, hy₂⟩ ↦ ⟨⟨c, hc, hy₁⟩, ⟨c, hc, hy₂⟩⟩, ?_⟩
  rintro ⟨⟨c₁, hc₁, hy₁⟩, ⟨c₂, hc₂, hy₂⟩⟩
  refine ⟨c₁ + c₂, add_nonneg hc₁ hc₂, ?_, ?_⟩
  · have heq : y + (c₁ + c₂) • ω = (y + c₁ • ω) + c₂ • ω := by rw [add_smul]; abel
    rw [heq]; exact C₁.add_mem hy₁ (PointedCone.smul_mem C₁ hc₂ hω₁)
  · have heq : y + (c₁ + c₂) • ω = (y + c₂ • ω) + c₁ • ω := by rw [add_smul]; abel
    rw [heq]; exact C₂.add_mem hy₂ (PointedCone.smul_mem C₂ hc₁ hω₂)

/-- Forming `linkCone` at $\omega$ commutes with finite indexed infimum `⨅ i, C i` whenever
$\omega \in C_i$ for every $i$. -/
theorem linkCone_iInf {ι : Type*} [Finite ι] {C : ι → PointedCone ℝ (Fin n → ℝ)}
    {ω : Fin n → ℝ} (hω : ∀ i, ω ∈ C i) :
    (⨅ i, C i).linkCone ω = ⨅ i, (C i).linkCone ω := by
  classical
  cases nonempty_fintype ι
  ext y
  simp only [mem_linkCone_iff, Submodule.mem_iInf]
  refine ⟨fun ⟨c, hc, hyc⟩ i ↦ ⟨c, hc, hyc i⟩, fun h ↦ ?_⟩
  choose c hc hyc using h
  refine ⟨∑ j : ι, c j, Finset.sum_nonneg fun j _ ↦ hc j, fun i ↦ ?_⟩
  have hdiff : 0 ≤ (∑ j : ι, c j) - c i := by
    have hle := Finset.single_le_sum (fun j _ ↦ hc j) (Finset.mem_univ i); linarith
  have heq : y + (∑ j : ι, c j) • ω = (y + c i • ω) + ((∑ j : ι, c j) - c i) • ω := by
    rw [sub_smul]; abel
  rw [heq]
  exact (C i).add_mem (hyc i) (PointedCone.smul_mem (C i) hdiff (hω i))

end PointedCone

end HPolyhedralAndLinkCones

section WeightedConeComplexes

open scoped Pointwise

/-- A weighted polyhedral cone complex in $\mathbb{R}^n$, consisting of a finite collection `cones`
of pointed cones `PointedCone ℝ (Fin n → ℝ)` and a nonnegative integer multiplicity function
`weight`. -/
@[ext]
structure WeightedConeComplex (n : ℕ) where
  /-- Finite collection of cones (maximal cells / facets) of the complex in $\mathbb{R}^n$. -/
  cones : Finset (PointedCone ℝ (Fin n → ℝ))
  /-- Multiplicity function assigning a nonnegative integer weight to each pointed cone. -/
  weight : PointedCone ℝ (Fin n → ℝ) → ℕ

namespace WeightedConeComplex

variable {n k : ℕ}

/-- Support $|\mathcal{F}| = \bigcup_{C \in \mathcal{F}} C \subseteq \mathbb{R}^n$ of a weighted
cone complex. -/
def support (F : WeightedConeComplex n) : Set (Fin n → ℝ) :=
  ⋃ C ∈ F.cones, (C : Set (Fin n → ℝ))

/-- Explicit union formula for `WeightedConeComplex.support`. -/
@[grind =]
lemma support_def (F : WeightedConeComplex n) :
    F.support = ⋃ C ∈ F.cones, (C : Set (Fin n → ℝ)) := rfl

/-- Membership characterization for `WeightedConeComplex.support`. -/
@[simp, grind =]
lemma mem_support_iff {F : WeightedConeComplex n} {x : Fin n → ℝ} :
    x ∈ F.support ↔ ∃ C ∈ F.cones, x ∈ C := by simp [support_def]

/-- Ambient linear support subspace $W(\mathcal{F}) = \bigsqcup_{C \in \mathcal{F}}
\mathrm{span}_{\mathbb{R}}(C) \le \mathbb{R}^n$. -/
noncomputable def supportSubspace (F : WeightedConeComplex n) : Submodule ℝ (Fin n → ℝ) :=
  F.cones.sup PointedCone.coneSpan

/-- Explicit supremum formula for `WeightedConeComplex.supportSubspace`. -/
@[grind =]
lemma supportSubspace_def (F : WeightedConeComplex n) :
    F.supportSubspace = F.cones.sup PointedCone.coneSpan := rfl

/-- Dimension $\dim(\mathcal{F}) = \max_{C \in \mathcal{F}} \dim(C)$ of a weighted cone complex. -/
noncomputable def complexDim (F : WeightedConeComplex n) : ℕ :=
  F.cones.sup PointedCone.coneDim

/-- Explicit supremum formula for `WeightedConeComplex.complexDim`. -/
@[grind =]
lemma complexDim_def (F : WeightedConeComplex n) :
    F.complexDim = F.cones.sup PointedCone.coneDim := rfl

/-- Codimension $\mathrm{codim}(\mathcal{F}) = n - \dim(\mathcal{F})$ of a weighted cone complex in
$\mathbb{R}^n$. -/
noncomputable def complexCodim (F : WeightedConeComplex n) : ℕ :=
  n - F.complexDim

/-- Definitional unfolding of `WeightedConeComplex.complexCodim`. -/
@[simp, grind =]
lemma complexCodim_def (F : WeightedConeComplex n) : F.complexCodim = n - F.complexDim := rfl

/-- Every cone in `F.cones` has dimension at most `F.complexDim`. -/
lemma coneDim_le_complexDim {F : WeightedConeComplex n} {C : PointedCone ℝ (Fin n → ℝ)}
    (hC : C ∈ F.cones) : C.coneDim ≤ F.complexDim :=
  Finset.le_sup (f := PointedCone.coneDim) hC

/-- `F.complexCodim` is bounded above by the codimension of every cone in `F.cones`. -/
lemma complexCodim_le_coneCodim {F : WeightedConeComplex n} {C : PointedCone ℝ (Fin n → ℝ)}
    (hC : C ∈ F.cones) : F.complexCodim ≤ C.coneCodim :=
  Nat.sub_le_sub_left (coneDim_le_complexDim hC) n

/-- `F.complexDim` is bounded above by the dimension of `F.supportSubspace`. -/
lemma complexDim_le_finrank_supportSubspace (F : WeightedConeComplex n) :
    F.complexDim ≤ Module.finrank ℝ F.supportSubspace :=
  Finset.sup_le fun _ hC ↦ Submodule.finrank_mono (Finset.le_sup (f := PointedCone.coneSpan) hC)

/-- Every weighted cone complex in $\mathbb{R}^n$ has dimension at most $n$. -/
lemma complexDim_le (F : WeightedConeComplex n) : F.complexDim ≤ n :=
  F.complexDim_le_finrank_supportSubspace.trans
    ((Submodule.finrank_le F.supportSubspace).trans (by simp))

/-- Dimension and codimension of a weighted cone complex in $\mathbb{R}^n$ sum to $n$. -/
lemma complexDim_add_complexCodim (F : WeightedConeComplex n) :
    F.complexDim + F.complexCodim = n := Nat.add_sub_of_le F.complexDim_le

/-- Subtracting `F.complexCodim` from $n$ recovers `F.complexDim`. -/
lemma sub_complexCodim_eq_complexDim (F : WeightedConeComplex n) :
    n - F.complexCodim = F.complexDim := Nat.sub_sub_self F.complexDim_le

/-- Osserman–Payne positive recession-covering predicate: every cone $C \in \mathcal{F}$ is
H-polyhedral with positive weight, and whenever `F.cones` is nonempty there exists a linear subspace
$L \le \mathbb{R}^n$ of dimension at most $\mathrm{codim}(\mathcal{F})$ satisfying
$|\mathcal{F}| + L = \mathbb{R}^n$. -/
def IsRecessionCoveringComplex (F : WeightedConeComplex n) : Prop :=
  (∀ C ∈ F.cones, C.IsHPolyhedral ∧ 0 < F.weight C) ∧
    (F.cones.Nonempty →
      ∃ L : Submodule ℝ (Fin n → ℝ),
        Module.finrank ℝ L ≤ F.complexCodim ∧
        F.support + (L : Set (Fin n → ℝ)) = Set.univ)

/-- Characterization of `WeightedConeComplex.IsRecessionCoveringComplex`. -/
@[simp, grind =]
lemma isRecessionCoveringComplex_iff {F : WeightedConeComplex n} :
    F.IsRecessionCoveringComplex ↔
      (∀ C ∈ F.cones, C.IsHPolyhedral ∧ 0 < F.weight C) ∧
        (F.cones.Nonempty →
          ∃ L : Submodule ℝ (Fin n → ℝ),
            Module.finrank ℝ L ≤ F.complexCodim ∧
            F.support + (L : Set (Fin n → ℝ)) = Set.univ) := Iff.rfl

/-- Purity predicate: every cone $C \in \mathcal{F}$ has dimension equal to `F.complexDim`. -/
def IsPureComplex (F : WeightedConeComplex n) : Prop :=
  ∀ C ∈ F.cones, C.coneDim = F.complexDim

/-- Characterization of `WeightedConeComplex.IsPureComplex`. -/
@[simp, grind =]
lemma isPureComplex_iff {F : WeightedConeComplex n} :
    F.IsPureComplex ↔ ∀ C ∈ F.cones, C.coneDim = F.complexDim := Iff.rfl

/-- Pure positive recession-covering complex predicate, combining `IsRecessionCoveringComplex` and
`IsPureComplex`. -/
def IsPureRecessionCoveringComplex (F : WeightedConeComplex n) : Prop :=
  F.IsRecessionCoveringComplex ∧ F.IsPureComplex

/-- Characterization of `WeightedConeComplex.IsPureRecessionCoveringComplex`. -/
@[simp, grind =]
lemma isPureRecessionCoveringComplex_iff {F : WeightedConeComplex n} :
    F.IsPureRecessionCoveringComplex ↔ F.IsRecessionCoveringComplex ∧ F.IsPureComplex := Iff.rfl

/-- Every pure recession-covering complex satisfies `IsRecessionCoveringComplex`. -/
lemma IsPureRecessionCoveringComplex.isRecessionCoveringComplex {F : WeightedConeComplex n}
    (hF : F.IsPureRecessionCoveringComplex) : F.IsRecessionCoveringComplex := hF.1

/-- Every pure recession-covering complex satisfies `IsPureComplex`. -/
lemma IsPureRecessionCoveringComplex.isPureComplex {F : WeightedConeComplex n}
    (hF : F.IsPureRecessionCoveringComplex) : F.IsPureComplex := hF.2

/-- Subspace cone complex associated to $L \le \mathbb{R}^n$, with single cone
`PointedCone.ofSubmodule L` and constant weight $1$. -/
def ofSubspace (L : Submodule ℝ (Fin n → ℝ)) : WeightedConeComplex n where
  cones := {PointedCone.ofSubmodule L}
  weight := fun _ ↦ 1

/-- The cones of `WeightedConeComplex.ofSubspace L` form the singleton
`{PointedCone.ofSubmodule L}`. -/
@[simp, grind =]
lemma cones_ofSubspace (L : Submodule ℝ (Fin n → ℝ)) :
    (ofSubspace L).cones = {PointedCone.ofSubmodule L} := rfl

/-- `WeightedConeComplex.ofSubspace L` assigns constant weight $1$. -/
@[simp, grind =]
lemma weight_ofSubspace (L : Submodule ℝ (Fin n → ℝ)) (C : PointedCone ℝ (Fin n → ℝ)) :
    (ofSubspace L).weight C = 1 := rfl

/-- The support of `WeightedConeComplex.ofSubspace L` is the underlying set of `L`. -/
@[simp, grind =]
lemma support_ofSubspace (L : Submodule ℝ (Fin n → ℝ)) :
    (ofSubspace L).support = (L : Set (Fin n → ℝ)) := by simp [support_def]

/-- The support subspace of `WeightedConeComplex.ofSubspace L` is `L`. -/
@[simp, grind =]
lemma supportSubspace_ofSubspace (L : Submodule ℝ (Fin n → ℝ)) :
    (ofSubspace L).supportSubspace = L := by simp [supportSubspace_def]

/-- The dimension of `WeightedConeComplex.ofSubspace L` equals `Module.finrank ℝ L`. -/
@[simp, grind =]
lemma complexDim_ofSubspace (L : Submodule ℝ (Fin n → ℝ)) :
    (ofSubspace L).complexDim = Module.finrank ℝ L := by simp [complexDim_def]

/-- The codimension of `WeightedConeComplex.ofSubspace L` equals $n - \dim_{\mathbb{R}} L$. -/
lemma complexCodim_ofSubspace (L : Submodule ℝ (Fin n → ℝ)) :
    (ofSubspace L).complexCodim = n - Module.finrank ℝ L := by simp

/-- Every linear subspace $L \le \mathbb{R}^n$ defines a pure recession-covering complex via
`WeightedConeComplex.ofSubspace`. -/
theorem isPureRecessionCoveringComplex_ofSubspace (L : Submodule ℝ (Fin n → ℝ)) :
    (ofSubspace L).IsPureRecessionCoveringComplex := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro C hC
    rw [cones_ofSubspace, Finset.mem_singleton] at hC; subst hC
    exact ⟨PointedCone.isHPolyhedral_ofSubmodule L, Nat.zero_lt_one⟩
  · intro _
    obtain ⟨L', hL'⟩ := Submodule.exists_isCompl L
    refine ⟨L', ?_, ?_⟩
    · have hgrass := Submodule.finrank_sup_add_finrank_inf_eq L L'
      rw [hL'.sup_eq_top, hL'.inf_eq_bot, finrank_top, Module.finrank_fin_fun,
        finrank_bot, add_zero] at hgrass
      rw [complexCodim_ofSubspace]; omega
    · rw [support_ofSubspace, ← Submodule.coe_sup, hL'.sup_eq_top, Submodule.top_coe]
  · intro C hC
    rw [cones_ofSubspace, Finset.mem_singleton] at hC; subst hC
    simp [complexDim_ofSubspace]

/-- For every linear subspace $L \le \mathbb{R}^n$, the complex `ofSubspace L` is pure. -/
theorem isPureComplex_ofSubspace (L : Submodule ℝ (Fin n → ℝ)) : (ofSubspace L).IsPureComplex :=
  (isPureRecessionCoveringComplex_ofSubspace L).isPureComplex

/-- For every linear subspace $L \le \mathbb{R}^n$, the complex `ofSubspace L` is
recession-covering. -/
theorem isRecessionCoveringComplex_ofSubspace (L : Submodule ℝ (Fin n → ℝ)) :
    (ofSubspace L).IsRecessionCoveringComplex :=
  (isPureRecessionCoveringComplex_ofSubspace L).isRecessionCoveringComplex

/-- Subspace intersection complex $\mathcal{F} \cap L$ with cones $C \sqcap L$ and unit weight. -/
noncomputable def interSubspace (F : WeightedConeComplex n) (L : Submodule ℝ (Fin n → ℝ)) :
    WeightedConeComplex n where
  cones := by classical exact F.cones.image (fun C ↦ C ⊓ PointedCone.ofSubmodule L)
  weight := fun _ ↦ 1

/-- Membership characterization for the cones of `WeightedConeComplex.interSubspace`. -/
@[simp, grind =]
lemma mem_cones_interSubspace_iff {F : WeightedConeComplex n} {L : Submodule ℝ (Fin n → ℝ)}
    {D : PointedCone ℝ (Fin n → ℝ)} :
    D ∈ (F.interSubspace L).cones ↔ ∃ C ∈ F.cones, C ⊓ PointedCone.ofSubmodule L = D := by
  classical simp [interSubspace]

/-- `WeightedConeComplex.interSubspace` assigns constant weight $1$. -/
@[simp, grind =]
lemma weight_interSubspace (F : WeightedConeComplex n) (L : Submodule ℝ (Fin n → ℝ))
    (C : PointedCone ℝ (Fin n → ℝ)) : (F.interSubspace L).weight C = 1 := rfl

/-- Support of `F.interSubspace L` equals `F.support ∩ L`. -/
@[simp, grind =]
theorem support_interSubspace (F : WeightedConeComplex n) (L : Submodule ℝ (Fin n → ℝ)) :
    (F.interSubspace L).support = F.support ∩ (L : Set (Fin n → ℝ)) := by
  ext x
  simp only [mem_support_iff, mem_cones_interSubspace_iff, Set.mem_inter_iff, SetLike.mem_coe]
  exact ⟨fun ⟨_, ⟨C, hC, rfl⟩, hxC, hxL⟩ ↦ ⟨⟨C, hC, hxC⟩, hxL⟩,
    fun ⟨⟨C, hC, hxC⟩, hxL⟩ ↦ ⟨C ⊓ PointedCone.ofSubmodule L, ⟨C, hC, rfl⟩, hxC, hxL⟩⟩

/-- The support subspace of `F.interSubspace L` is contained in `F.supportSubspace ⊓ L`. -/
lemma supportSubspace_interSubspace_le (F : WeightedConeComplex n) (L : Submodule ℝ (Fin n → ℝ)) :
    (F.interSubspace L).supportSubspace ≤ F.supportSubspace ⊓ L := by
  refine Finset.sup_le fun D hD ↦ ?_
  rcases mem_cones_interSubspace_iff.mp hD with ⟨C, hC, rfl⟩
  exact (PointedCone.coneSpan_inf_le C (PointedCone.ofSubmodule L)).trans
    (inf_le_inf (Finset.le_sup (f := PointedCone.coneSpan) hC) (by simp))

/-- Binary complex intersection $\mathcal{F}_1 \cap \mathcal{F}_2$ with cones $C_1 \sqcap C_2$ and
unit weight. -/
noncomputable def inter (F₁ F₂ : WeightedConeComplex n) : WeightedConeComplex n where
  cones := by classical exact (F₁.cones ×ˢ F₂.cones).image (fun p ↦ p.1 ⊓ p.2)
  weight := fun _ ↦ 1

/-- Membership characterization for the cones of `WeightedConeComplex.inter`. -/
@[simp, grind =]
lemma mem_cones_inter_iff {F₁ F₂ : WeightedConeComplex n} {D : PointedCone ℝ (Fin n → ℝ)} :
    D ∈ (F₁.inter F₂).cones ↔ ∃ C₁ ∈ F₁.cones, ∃ C₂ ∈ F₂.cones, C₁ ⊓ C₂ = D := by
  classical
  simp only [inter, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨C₁, C₂, ⟨h₁, h₂⟩, heq⟩ ↦ ⟨C₁, h₁, C₂, h₂, heq⟩,
    fun ⟨C₁, h₁, C₂, h₂, heq⟩ ↦ ⟨C₁, C₂, ⟨h₁, h₂⟩, heq⟩⟩

/-- `WeightedConeComplex.inter` assigns constant weight $1$. -/
@[simp, grind =]
lemma weight_inter (F₁ F₂ : WeightedConeComplex n) (C : PointedCone ℝ (Fin n → ℝ)) :
    (F₁.inter F₂).weight C = 1 := rfl

/-- Support of `F₁.inter F₂` equals `F₁.support ∩ F₂.support`. -/
@[simp, grind =]
theorem support_inter (F₁ F₂ : WeightedConeComplex n) :
    (F₁.inter F₂).support = F₁.support ∩ F₂.support := by
  ext x
  simp only [mem_support_iff, mem_cones_inter_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨_, ⟨C₁, h₁, C₂, h₂, rfl⟩, hx₁, hx₂⟩ ↦ ⟨⟨C₁, h₁, hx₁⟩, ⟨C₂, h₂, hx₂⟩⟩,
    fun ⟨⟨C₁, h₁, hx₁⟩, ⟨C₂, h₂, hx₂⟩⟩ ↦ ⟨C₁ ⊓ C₂, ⟨C₁, h₁, C₂, h₂, rfl⟩, hx₁, hx₂⟩⟩

/-- The support subspace of `F₁.inter F₂` is contained in
`F₁.supportSubspace ⊓ F₂.supportSubspace`. -/
lemma supportSubspace_inter_le (F₁ F₂ : WeightedConeComplex n) :
    (F₁.inter F₂).supportSubspace ≤ F₁.supportSubspace ⊓ F₂.supportSubspace := by
  refine Finset.sup_le fun D hD ↦ ?_
  rcases mem_cones_inter_iff.mp hD with ⟨C₁, h₁, C₂, h₂, rfl⟩
  exact (PointedCone.coneSpan_inf_le C₁ C₂).trans
    (inf_le_inf (Finset.le_sup (f := PointedCone.coneSpan) h₁)
      (Finset.le_sup (f := PointedCone.coneSpan) h₂))

/-- Indexed $k$-fold complex intersection $\bigcap_{i=0}^{k-1} \mathcal{F}_i$ with cones
`⨅ i, C i` and unit weight. -/
noncomputable def iInter (F : Fin k → WeightedConeComplex n) : WeightedConeComplex n where
  cones := by
    classical
    exact (Fintype.piFinset (fun i : Fin k ↦ (F i).cones)).image (fun C ↦ ⨅ i : Fin k, C i)
  weight := fun _ ↦ 1

/-- Membership characterization for the cones of `WeightedConeComplex.iInter`. -/
@[simp, grind =]
lemma mem_cones_iInter_iff {F : Fin k → WeightedConeComplex n} {D : PointedCone ℝ (Fin n → ℝ)} :
    D ∈ (iInter F).cones ↔
      ∃ C : Fin k → PointedCone ℝ (Fin n → ℝ),
        (∀ i : Fin k, C i ∈ (F i).cones) ∧ (⨅ i : Fin k, C i) = D := by
  classical simp [iInter, Fintype.mem_piFinset]

/-- `WeightedConeComplex.iInter` assigns constant weight $1$. -/
@[simp, grind =]
lemma weight_iInter (F : Fin k → WeightedConeComplex n) (C : PointedCone ℝ (Fin n → ℝ)) :
    (iInter F).weight C = 1 := rfl

/-- Support of `iInter F` equals `⋂ i, (F i).support`. -/
@[simp, grind =]
theorem support_iInter (F : Fin k → WeightedConeComplex n) :
    (iInter F).support = ⋂ i : Fin k, (F i).support := by
  ext x
  simp only [mem_support_iff, mem_cones_iInter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, hx⟩ i
    rw [Submodule.mem_iInf] at hx
    exact ⟨C i, hC i, hx i⟩
  · intro h
    choose C hC hx using h
    exact ⟨⨅ i, C i, ⟨C, hC, rfl⟩, (Submodule.mem_iInf _).mpr hx⟩

/-- The support subspace of `iInter F` is contained in `⨅ i, (F i).supportSubspace`. -/
lemma supportSubspace_iInter_le (F : Fin k → WeightedConeComplex n) :
    (iInter F).supportSubspace ≤ ⨅ i : Fin k, (F i).supportSubspace := by
  refine Finset.sup_le fun D hD ↦ ?_
  rcases mem_cones_iInter_iff.mp hD with ⟨C, hC, rfl⟩
  refine (PointedCone.coneSpan_iInf_le C).trans (le_iInf fun i ↦ ?_)
  exact (iInf_le (fun j ↦ (C j).coneSpan) i).trans
    (Finset.le_sup (f := PointedCone.coneSpan) (hC i))

/-- Local tangent link complex $\mathrm{link}_\omega(\mathcal{F})$ at $\omega \in \mathbb{R}^n$,
whose cones are `C.linkCone ω` for $C \in \mathcal{F}$ with $\omega \in C$ and whose multiplicity
sums `F.weight` over the fiber $\{C \in \mathcal{F} \mid \omega \in C \land C.\mathrm{linkCone}\,
\omega = D\}$. -/
noncomputable def complexLink (F : WeightedConeComplex n) (ω : Fin n → ℝ) :
    WeightedConeComplex n where
  cones := by classical exact (F.cones.filter (fun C ↦ ω ∈ C)).image (fun C ↦ C.linkCone ω)
  weight D :=
    ∑ᶠ C ∈ {C : PointedCone ℝ (Fin n → ℝ) | C ∈ F.cones ∧ ω ∈ C ∧ C.linkCone ω = D}, F.weight C

/-- Membership characterization for the cones of `WeightedConeComplex.complexLink`. -/
@[simp, grind =]
lemma mem_cones_complexLink_iff {F : WeightedConeComplex n} {ω : Fin n → ℝ}
    {D : PointedCone ℝ (Fin n → ℝ)} :
    D ∈ (F.complexLink ω).cones ↔ ∃ C ∈ F.cones, ω ∈ C ∧ C.linkCone ω = D := by
  classical
  simp only [complexLink, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨C, ⟨hC, hω⟩, heq⟩ ↦ ⟨C, hC, hω, heq⟩, fun ⟨C, hC, hω, heq⟩ ↦ ⟨C, ⟨hC, hω⟩, heq⟩⟩

/-- Fiber-sum weight formula for `WeightedConeComplex.complexLink`. -/
@[simp, grind =]
lemma weight_complexLink (F : WeightedConeComplex n) (ω : Fin n → ℝ)
    (D : PointedCone ℝ (Fin n → ℝ)) :
    (F.complexLink ω).weight D =
      ∑ᶠ C ∈ {C : PointedCone ℝ (Fin n → ℝ) | C ∈ F.cones ∧ ω ∈ C ∧ C.linkCone ω = D},
        F.weight C := rfl

/-- Whenever $\omega \notin |\mathcal{F}|$, the link complex `F.complexLink ω` has no cones. -/
lemma cones_complexLink_eq_empty_of_notMem_support {F : WeightedConeComplex n} {ω : Fin n → ℝ}
    (hω : ω ∉ F.support) : (F.complexLink ω).cones = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro D hD
  rcases mem_cones_complexLink_iff.mp hD with ⟨C, hC, hωC, _⟩
  exact hω (mem_support_iff.mpr ⟨C, hC, hωC⟩)

/-- Every cone of `F.complexLink ω` is H-polyhedral whenever every cone of `F` is H-polyhedral. -/
theorem isHPolyhedral_of_mem_cones_complexLink {F : WeightedConeComplex n}
    (hF : ∀ C ∈ F.cones, C.IsHPolyhedral) {ω : Fin n → ℝ} {D : PointedCone ℝ (Fin n → ℝ)}
    (hD : D ∈ (F.complexLink ω).cones) : D.IsHPolyhedral := by
  rcases mem_cones_complexLink_iff.mp hD with ⟨C, hC, hω, rfl⟩
  exact (hF C hC).linkCone hω

/-- Every cone of `F.complexLink ω` has strictly positive weight whenever `F` satisfies
`IsRecessionCoveringComplex`. -/
theorem weight_pos_of_mem_cones_complexLink {F : WeightedConeComplex n}
    (hF : F.IsRecessionCoveringComplex) {ω : Fin n → ℝ} {D : PointedCone ℝ (Fin n → ℝ)}
    (hD : D ∈ (F.complexLink ω).cones) : 0 < (F.complexLink ω).weight D := by
  classical
  rcases mem_cones_complexLink_iff.mp hD with ⟨C, hC, hω, rfl⟩
  rw [weight_complexLink]
  let S : Finset (PointedCone ℝ (Fin n → ℝ)) :=
    F.cones.filter (fun C' ↦ ω ∈ C' ∧ C'.linkCone ω = C.linkCone ω)
  have hS : {C' : PointedCone ℝ (Fin n → ℝ) | C' ∈ F.cones ∧ ω ∈ C' ∧
      C'.linkCone ω = C.linkCone ω} = (S : Set (PointedCone ℝ (Fin n → ℝ))) := by
    ext C'; simp [S]
  rw [hS, finsum_mem_coe_finset]
  exact lt_of_lt_of_le (hF.1 C hC).2
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hC, hω, rfl⟩))

/-- The cones of `F.complexLink 0` coincide with `F.cones`. -/
@[simp]
lemma cones_complexLink_zero (F : WeightedConeComplex n) :
    (F.complexLink 0).cones = F.cones := by
  ext D
  rw [mem_cones_complexLink_iff]
  exact ⟨fun ⟨C, hC, _, heq⟩ ↦ by rwa [← heq, PointedCone.linkCone_zero],
    fun hD ↦ ⟨D, hD, D.zero_mem, D.linkCone_zero⟩⟩

/-- For every cone `D ∈ F.cones`, `(F.complexLink 0).weight D` equals `F.weight D`. -/
lemma weight_complexLink_zero_of_mem (F : WeightedConeComplex n)
    {D : PointedCone ℝ (Fin n → ℝ)} (hD : D ∈ F.cones) :
    (F.complexLink 0).weight D = F.weight D := by
  rw [weight_complexLink]
  have hset : {C : PointedCone ℝ (Fin n → ℝ) | C ∈ F.cones ∧ (0 : Fin n → ℝ) ∈ C ∧
      C.linkCone 0 = D} = ({D} : Set (PointedCone ℝ (Fin n → ℝ))) := by
    ext C
    simp only [Set.mem_ofPred_eq, PointedCone.linkCone_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, heq⟩ ↦ heq, fun heq ↦ ⟨heq ▸ hD, C.zero_mem, heq⟩⟩
  rw [hset, finsum_mem_singleton]

/-- If `F.weight` vanishes outside `F.cones`, then `F.complexLink 0 = F`. -/
lemma complexLink_zero_of_weight_eq_zero (F : WeightedConeComplex n)
    (hw : ∀ C ∉ F.cones, F.weight C = 0) : F.complexLink 0 = F := by
  ext D
  · exact F.cones_complexLink_zero ▸ Iff.rfl
  · by_cases hD : D ∈ F.cones
    · exact weight_complexLink_zero_of_mem F hD
    · rw [hw D hD, weight_complexLink]
      have hemp : {C : PointedCone ℝ (Fin n → ℝ) | C ∈ F.cones ∧ (0 : Fin n → ℝ) ∈ C ∧
          C.linkCone 0 = D} = ∅ := by
        ext C
        simp only [Set.mem_ofPred_eq, PointedCone.linkCone_zero, Set.mem_empty_iff_false,
          iff_false, not_and]
        exact fun hCF _ heq ↦ hD (heq ▸ hCF)
      rw [hemp, finsum_mem_empty]

/-- If `F` is pure and $\omega \in |\mathcal{F}|$, then `F.complexLink ω` is pure of the same
dimension `F.complexDim`. -/
theorem complexDim_complexLink_of_isPureComplex {F : WeightedConeComplex n}
    (hF : F.IsPureComplex) {ω : Fin n → ℝ} (hω : ω ∈ F.support) :
    (F.complexLink ω).complexDim = F.complexDim := by
  rcases mem_support_iff.mp hω with ⟨C₀, hC₀, hωC₀⟩
  apply le_antisymm
  · refine Finset.sup_le fun D hD ↦ ?_
    rcases mem_cones_complexLink_iff.mp hD with ⟨C, hC, hωC, rfl⟩
    rw [PointedCone.coneDim_linkCone_of_mem hωC]
    exact coneDim_le_complexDim hC
  · rw [← hF C₀ hC₀, ← PointedCone.coneDim_linkCone_of_mem hωC₀]
    exact coneDim_le_complexDim (mem_cones_complexLink_iff.mpr ⟨C₀, hC₀, hωC₀, rfl⟩)

/-- If `F` is a pure weighted cone complex and $\omega \in |\mathcal{F}|$, then `F.complexLink ω`
has the same codimension `F.complexCodim`. -/
theorem complexCodim_complexLink_of_isPureComplex {F : WeightedConeComplex n}
    (hF : F.IsPureComplex) {ω : Fin n → ℝ} (hω : ω ∈ F.support) :
    (F.complexLink ω).complexCodim = F.complexCodim := by
  simp only [complexCodim_def, complexDim_complexLink_of_isPureComplex hF hω]

/-- For any pure weighted cone complex `F` and $\omega \in \mathbb{R}^n$, the local link
complex `F.complexLink ω` is pure. -/
theorem isPureComplex_complexLink {F : WeightedConeComplex n} (hF : F.IsPureComplex)
    (ω : Fin n → ℝ) : (F.complexLink ω).IsPureComplex := by
  by_cases hω : ω ∈ F.support
  · intro D hD
    rcases mem_cones_complexLink_iff.mp hD with ⟨C, hC, hωC, rfl⟩
    rw [PointedCone.coneDim_linkCone_of_mem hωC, hF C hC,
      complexDim_complexLink_of_isPureComplex hF hω]
  · intro D hD
    rw [cones_complexLink_eq_empty_of_notMem_support hω] at hD
    exact absurd hD (Finset.notMem_empty D)

/-- Taking `complexLink` at $\omega$ commutes with $k$-fold complex intersection `iInter` on cone
sets without any extra polyhedrality hypothesis on `PointedCone`. -/
theorem cones_complexLink_iInter (F : Fin k → WeightedConeComplex n) (ω : Fin n → ℝ) :
    ((iInter F).complexLink ω).cones = (iInter (fun i ↦ (F i).complexLink ω)).cones := by
  ext D
  simp only [mem_cones_complexLink_iff, mem_cones_iInter_iff]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, hωC, rfl⟩
    rw [Submodule.mem_iInf] at hωC
    exact ⟨fun i ↦ (C i).linkCone ω, fun i ↦ ⟨C i, hC i, hωC i, rfl⟩,
      (PointedCone.linkCone_iInf hωC).symm⟩
  · rintro ⟨G, hG, rfl⟩
    choose C hC hωC hCG using hG
    refine ⟨⨅ i, C i, ⟨C, hC, rfl⟩, (Submodule.mem_iInf _).mpr hωC, ?_⟩
    rw [PointedCone.linkCone_iInf hωC, funext hCG]

/-- Support of `(iInter F).complexLink ω` equals that of `iInter (fun i ↦ (F i).complexLink ω)`. -/
theorem support_complexLink_iInter (F : Fin k → WeightedConeComplex n) (ω : Fin n → ℝ) :
    ((iInter F).complexLink ω).support = (iInter (fun i ↦ (F i).complexLink ω)).support := by
  simp only [support_def, cones_complexLink_iInter F ω]

/-- The dimension of `(iInter F).complexLink ω` equals the dimension of
`iInter (fun i ↦ (F i).complexLink ω)`. -/
theorem complexDim_complexLink_iInter (F : Fin k → WeightedConeComplex n) (ω : Fin n → ℝ) :
    ((iInter F).complexLink ω).complexDim = (iInter (fun i ↦ (F i).complexLink ω)).complexDim := by
  simp only [complexDim_def, cones_complexLink_iInter F ω]

/-- The codimension of `(iInter F).complexLink ω` equals the codimension of
`iInter (fun i ↦ (F i).complexLink ω)`. -/
theorem complexCodim_complexLink_iInter (F : Fin k → WeightedConeComplex n) (ω : Fin n → ℝ) :
    ((iInter F).complexLink ω).complexCodim =
      (iInter (fun i ↦ (F i).complexLink ω)).complexCodim := by
  simp only [complexCodim_def, complexDim_complexLink_iInter F ω]

end WeightedConeComplex

end WeightedConeComplexes

section PlanarSeparationWitnesses

namespace PointedCone

/-- The pointed convex cone in $\mathbb{R}^2$ consisting of the open upper half-plane
$\{(x_0, x_1) \in \mathbb{R}^2 \mid 0 < x_1\}$ together with the origin $(0, 0)$. -/
def strictHalfspaceCone2D : PointedCone ℝ (Fin 2 → ℝ) where
  carrier := {x : Fin 2 → ℝ | 0 < x 1 ∨ x = 0}
  zero_mem' := Or.inr rfl
  add_mem' {x y} hx hy := by
    rcases hx with hx1 | rfl
    · rcases hy with hy1 | rfl
      · exact Or.inl (add_pos hx1 hy1)
      · rw [add_zero]; exact Or.inl hx1
    · rwa [zero_add]
  smul_mem' c {x} hx := by
    rcases eq_or_lt_of_le c.2 with hc0 | hc_pos
    · have hc : c = 0 := Subtype.ext hc0.symm
      right; simp [hc]
    · rcases hx with hx1 | rfl
      · left; exact mul_pos hc_pos hx1
      · right; simp

/-- Membership characterization for `PointedCone.strictHalfspaceCone2D`. -/
@[simp, grind =]
lemma mem_strictHalfspaceCone2D_iff {x : Fin 2 → ℝ} :
    x ∈ strictHalfspaceCone2D ↔ 0 < x 1 ∨ x = 0 := Iff.rfl

/-- Non-tautology witness: `strictHalfspaceCone2D` is a genuine `PointedCone` in $\mathbb{R}^2$
that fails `IsHPolyhedral` because it is not topologically closed. -/
theorem not_isHPolyhedral_strictHalfspaceCone2D : ¬ strictHalfspaceCone2D.IsHPolyhedral := by
  intro hC
  let f : ℝ → (Fin 2 → ℝ) := fun t i ↦ if i = 0 then 1 else t
  have hf : Continuous f := continuous_pi fun i ↦ by
    fin_cases i <;> dsimp [f] <;> [exact continuous_const; exact continuous_id]
  have hclosed : IsClosed (f ⁻¹' (strictHalfspaceCone2D : Set (Fin 2 → ℝ))) :=
    hC.isClosed.preimage hf
  have hpre : f ⁻¹' (strictHalfspaceCone2D : Set (Fin 2 → ℝ)) = Set.Ioi (0 : ℝ) := by
    ext t
    have hne : f t ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; simp [f] at this
    simp [hne, f]
  rw [hpre] at hclosed
  have h0 : (0 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    rw [← hclosed.closure_eq, closure_Ioi]; exact Set.mem_Ici.mpr le_rfl
  exact lt_irrefl (0 : ℝ) h0

/-- Non-vacuity witness on nontrivial $\mathbb{R}^2$ for `PointedCone.IsHPolyhedral`. -/
theorem exists_isHPolyhedral_nontrivial :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (C : PointedCone ℝ (Fin 2 → ℝ)),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ C.IsHPolyhedral := by
  let L₀ : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {Pi.single 0 1}
  refine ⟨inferInstance, PointedCone.ofSubmodule L₀, ?_, ?_, isHPolyhedral_ofSubmodule L₀⟩
  · intro hbot
    have hmem : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) ∈ (⊥ : PointedCone ℝ (Fin 2 → ℝ)) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_bot] at hmem
    have h0 := congr_fun hmem 0
    simp at h0
  · intro htop
    have hmem : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ∈ L₀ := by
      change (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ∈ PointedCone.ofSubmodule L₀
      rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have h1 := congr_fun hc 1
    simp at h1

/-- Non-tautology witness on nontrivial $\mathbb{R}^2$ for `PointedCone.IsHPolyhedral`. -/
theorem exists_not_isHPolyhedral_nontrivial :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (C : PointedCone ℝ (Fin 2 → ℝ)), ¬ C.IsHPolyhedral :=
  ⟨inferInstance, strictHalfspaceCone2D, not_isHPolyhedral_strictHalfspaceCone2D⟩

end PointedCone

namespace WeightedConeComplex

/-- Coordinate line $L_0 = \mathbb{R} e_0 \le \mathbb{R}^2$ spanned by $(1, 0)$. -/
def coordLineSubspace2D : Submodule ℝ (Fin 2 → ℝ) :=
  Submodule.span ℝ {Pi.single 0 1}

/-- Membership characterization for `WeightedConeComplex.coordLineSubspace2D`. -/
@[simp, grind =]
lemma mem_coordLineSubspace2D_iff {x : Fin 2 → ℝ} : x ∈ coordLineSubspace2D ↔ x 1 = 0 := by
  rw [coordLineSubspace2D, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by simp [← hc], fun hx1 ↦ ⟨x 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [hx1]

/-- `WeightedConeComplex.coordLineSubspace2D` has real dimension $1$. -/
@[simp, grind =]
lemma finrank_coordLineSubspace2D : Module.finrank ℝ coordLineSubspace2D = 1 := by
  refine finrank_span_singleton fun h ↦ ?_
  have h0 := congr_fun h 0; simp at h0

/-- `ofSubspace coordLineSubspace2D` is a pure recession-covering complex in $\mathbb{R}^2$ of
dimension $1$ and codimension $1$. -/
theorem isPureRecessionCoveringComplex_ofSubspace_coordLineSubspace2D :
    (ofSubspace coordLineSubspace2D).IsPureRecessionCoveringComplex :=
  isPureRecessionCoveringComplex_ofSubspace coordLineSubspace2D

/-- The complex `ofSubspace coordLineSubspace2D` in $\mathbb{R}^2$ has dimension $1$. -/
theorem complexDim_ofSubspace_coordLineSubspace2D :
    (ofSubspace coordLineSubspace2D).complexDim = 1 := by
  rw [complexDim_ofSubspace, finrank_coordLineSubspace2D]

/-- The complex `ofSubspace coordLineSubspace2D` in $\mathbb{R}^2$ has codimension $1$. -/
theorem complexCodim_ofSubspace_coordLineSubspace2D :
    (ofSubspace coordLineSubspace2D).complexCodim = 1 := by
  rw [complexCodim_ofSubspace, finrank_coordLineSubspace2D]

/-- Non-tautology witness: equipping `{ofSubmodule coordLineSubspace2D}` with zero weight fails
`IsRecessionCoveringComplex`. -/
theorem exists_not_isRecessionCoveringComplex_nontrivial :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (F : WeightedConeComplex 2), ¬ F.IsRecessionCoveringComplex := by
  refine ⟨inferInstance,
    { cones := {PointedCone.ofSubmodule coordLineSubspace2D}, weight := fun _ ↦ 0 }, fun h ↦ ?_⟩
  exact Nat.lt_irrefl 0 (h.1 _ (Finset.mem_singleton_self _)).2

/-- Mixed-dimension complex `{⊥, ⊤}` in $\mathbb{R}^2$ with constant weight $1$. -/
noncomputable def mixedDimComplex2D : WeightedConeComplex 2 where
  cones := by classical exact {⊥, ⊤}
  weight := fun _ ↦ 1

/-- Membership characterization for the cones of `WeightedConeComplex.mixedDimComplex2D`. -/
@[simp, grind =]
lemma mem_cones_mixedDimComplex2D_iff {C : PointedCone ℝ (Fin 2 → ℝ)} :
    C ∈ mixedDimComplex2D.cones ↔ C = ⊥ ∨ C = ⊤ := by
  classical simp [mixedDimComplex2D]

/-- `WeightedConeComplex.mixedDimComplex2D` assigns constant weight $1$. -/
@[simp, grind =]
lemma weight_mixedDimComplex2D (C : PointedCone ℝ (Fin 2 → ℝ)) :
    mixedDimComplex2D.weight C = 1 := rfl

/-- `mixedDimComplex2D` satisfies `IsRecessionCoveringComplex` in $\mathbb{R}^2$. -/
theorem isRecessionCoveringComplex_mixedDimComplex2D :
    mixedDimComplex2D.IsRecessionCoveringComplex := by
  refine ⟨?_, fun _ ↦ ⟨⊥, by simp, ?_⟩⟩
  · intro C hC
    rcases mem_cones_mixedDimComplex2D_iff.mp hC with rfl | rfl
    · exact ⟨PointedCone.isHPolyhedral_bot, Nat.zero_lt_one⟩
    · exact ⟨PointedCone.isHPolyhedral_top, Nat.zero_lt_one⟩
  · ext x
    simp only [Set.mem_univ, iff_true, Set.mem_add]
    exact ⟨x, mem_support_iff.mpr ⟨⊤, mem_cones_mixedDimComplex2D_iff.mpr (Or.inr rfl), trivial⟩,
      0, Submodule.zero_mem ⊥, add_zero x⟩

/-- `mixedDimComplex2D` is not pure because its cones have dimensions $0 \ne 2$. -/
theorem not_isPureComplex_mixedDimComplex2D : ¬ mixedDimComplex2D.IsPureComplex := by
  intro h
  have h0 := h ⊥ (mem_cones_mixedDimComplex2D_iff.mpr (Or.inl rfl))
  have h2 := h ⊤ (mem_cones_mixedDimComplex2D_iff.mpr (Or.inr rfl))
  rw [PointedCone.coneDim_bot] at h0
  rw [PointedCone.coneDim_top] at h2
  omega

/-- `mixedDimComplex2D` is not a pure recession-covering complex because it fails purity. -/
theorem not_isPureRecessionCoveringComplex_mixedDimComplex2D :
    ¬ mixedDimComplex2D.IsPureRecessionCoveringComplex :=
  fun h ↦ not_isPureComplex_mixedDimComplex2D h.isPureComplex

/-- Strict separation witness: on nontrivial $\mathbb{R}^2$, `mixedDimComplex2D` is
recession-covering but not pure. -/
theorem exists_isRecessionCoveringComplex_and_not_isPureComplex :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (F : WeightedConeComplex 2),
      F.IsRecessionCoveringComplex ∧ ¬ F.IsPureComplex :=
  ⟨inferInstance, mixedDimComplex2D, isRecessionCoveringComplex_mixedDimComplex2D,
    not_isPureComplex_mixedDimComplex2D⟩

end WeightedConeComplex

end PlanarSeparationWitnesses
