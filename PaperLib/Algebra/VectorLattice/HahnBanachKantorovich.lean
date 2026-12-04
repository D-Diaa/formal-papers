module

public import PaperLib.Algebra.VectorLattice.OrderCauchy
public import PaperLib.Analysis.OperatorTheory.SublinearOperator.Basic

import Mathlib.Data.Finsupp.Defs
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Order.Zorn
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The Hahn–Banach–Kantorovich Theorem for Dedekind Complete Vector Lattices

Vector-lattice sublinear maps (`PaperLib.Subadditive.IsSublinearMap`), the
Hahn–Banach–Kantorovich dominated linear extension theorem into Dedekind complete real vector
lattices (`VectorLattice.IsDedekindComplete`), positive-part and majorizing-subspace corollaries,
and non-vacuity and sharpness witnesses:

1. **Vector-lattice sublinear maps**: positivity-part (`VectorLattice.isSublinearMap_posPart`),
   modulus (`VectorLattice.isSublinearMap_abs`), positive-linear composition with positive part
   (`VectorLattice.isSublinearMap_comp_posPart`), and the negative-modulus non-example
   (`VectorLattice.not_isSublinearMap_neg_abs_real`), building on
   `PaperLib.Subadditive.IsSublinearMap`.
2. **Hahn–Banach–Kantorovich theorem (`VectorLattice.exists_extension_of_le_sublinear`)**: every
   linear operator $f : M \to F$ defined on a subspace $M \subseteq E$ and dominated by a
   sublinear map $p : E \to F$ taking values in a Dedekind complete real vector lattice $F$ admits
   a global linear extension $g : E \to F$ satisfying $g(x) \le p(x)$ for all $x \in E$; when $p$
   is even, $|g(x)| \le p(x)$ for all $x \in E$.
3. **Positive-linear extension corollaries**:
   `VectorLattice.exists_linearExtension_between_zero_and_pos` (extensions dominated by $S(x^+)$
   yield positive operators $0 \le g \le S$) and
   `VectorLattice.exists_positive_extension_of_majorizing` (Kantorovich's extension theorem for
   positive operators on majorizing subspaces).
4. **Non-vacuity and sharpness witnesses**: concrete positive witnesses on `ℝ × ℝ`, the
   negative-modulus non-example on `ℝ`, and a sharpness counterexample on
   $F = C([0, 1], \mathbb{R})$ demonstrating that Dedekind completeness of the codomain cannot be
   dropped.

## Main declarations

- `VectorLattice.isSublinearMap_posPart`, `VectorLattice.isSublinearMap_abs`,
  `VectorLattice.isSublinearMap_comp_posPart`
- `VectorLattice.exists_extension_of_le_sublinear`,
  `VectorLattice.exists_extension_abs_le_of_even_sublinear`
- `VectorLattice.exists_linearExtension_between_zero_and_pos`,
  `VectorLattice.exists_positive_extension_of_majorizing`
- `VectorLattice.exists_extension_of_le_sublinear_prod_real_witness`,
  `VectorLattice.exists_linearExtension_between_zero_and_pos_prod_real_witness`,
  `VectorLattice.not_isSublinearMap_neg_abs_real`,
  `VectorLattice.exists_not_isDedekindComplete_not_exists_extension_of_le_sublinear`
-/

public section

namespace VectorLattice

open PaperLib.VectorLattice

universe u v

/-! ### Sublinear Maps -/

section VectorLatticeSublinear

/-- The positive-part map `x ↦ x⁺` on a real vector lattice is sublinear. -/
theorem isSublinearMap_posPart {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] :
    PaperLib.Subadditive.IsSublinearMap (fun x : E ↦ x⁺) :=
  PaperLib.Subadditive.isSublinearMap_iff.mpr
    ⟨posPart_add_le, fun _ hr x ↦ posPart_smul_of_nonneg hr x⟩

/-- The lattice modulus `x ↦ |x|` on a real vector lattice is sublinear. -/
theorem isSublinearMap_abs {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] :
    PaperLib.Subadditive.IsSublinearMap (fun x : E ↦ |x|) :=
  PaperLib.Subadditive.isSublinearMap_iff.mpr
    ⟨abs_add_le, fun _ hr x ↦ by dsimp only; rw [abs_smul, abs_of_nonneg hr]⟩

private lemma monotone_linearMap_of_map_nonneg {H F : Type*} [AddCommGroup H] [Preorder H]
    [IsOrderedAddMonoid H] [Module ℝ H] [AddCommGroup F] [Preorder F] [IsOrderedAddMonoid F]
    [Module ℝ F] {S : H →ₗ[ℝ] F} (hS : ∀ x : H, 0 ≤ x → 0 ≤ S x) : Monotone S := by
  intro x y hxy
  have h0 : 0 ≤ S (y - x) := hS (y - x) (sub_nonneg.mpr hxy)
  rw [S.map_sub, sub_nonneg] at h0
  exact h0

/-- Composition `x ↦ S (x⁺)` of positive part with a positive linear map `S` is sublinear. -/
theorem isSublinearMap_comp_posPart {H F : Type*} [AddCommGroup H] [Lattice H]
    [IsOrderedAddMonoid H] [Module ℝ H] [PosSMulMono ℝ H] [AddCommGroup F] [Preorder F]
    [IsOrderedAddMonoid F] [Module ℝ F] {S : H →ₗ[ℝ] F} (hS : ∀ x : H, 0 ≤ x → 0 ≤ S x) :
    PaperLib.Subadditive.IsSublinearMap (fun x : H ↦ S x⁺) :=
  (PaperLib.Subadditive.IsSublinearMap.of_linearMap S).comp_of_monotone
    (monotone_linearMap_of_map_nonneg hS) isSublinearMap_posPart

end VectorLatticeSublinear

/-! ### The Hahn–Banach–Kantorovich Extension Theorem -/

section ExtensionTheorem

private lemma sub_le_sub_of_add_le_add {F : Type*} [AddCommGroup F] [Preorder F]
    [IsOrderedAddMonoid F] {a b c d : F} (h : a + b ≤ c + d) : a - c ≤ d - b := by
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  simpa only [add_comm] using h

private lemma exists_between_of_sublinear_step {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]
    [IsDedekindComplete F] (p : E → F) (hp : PaperLib.Subadditive.IsSublinearMap p)
    (φ : E →ₗ.[ℝ] F) (hφ : ∀ y : φ.domain, φ y ≤ p y) (x₀ : E) :
    ∃ c : F, (∀ u : φ.domain, φ u - c ≤ p ((u : E) - x₀)) ∧
      ∀ v : φ.domain, φ v + c ≤ p ((v : E) + x₀) := by
  let S : Set F := {z : F | ∃ u : φ.domain, z = φ u - p ((u : E) - x₀)}
  have hne : S.Nonempty := ⟨φ 0 - p ((0 : E) - x₀), 0, rfl⟩
  have hpair : ∀ u v : φ.domain, φ u - p ((u : E) - x₀) ≤ p ((v : E) + x₀) - φ v := by
    intro u v
    have hsum : φ u + φ v ≤ p ((u : E) - x₀) + p ((v : E) + x₀) := by
      calc
        φ u + φ v = φ (u + v) := (φ.map_add u v).symm
        _ ≤ p ((u : E) + (v : E)) := hφ (u + v)
        _ = p (((u : E) - x₀) + ((v : E) + x₀)) := by abel_nf
        _ ≤ p ((u : E) - x₀) + p ((v : E) + x₀) := hp.subadditive _ _
    exact sub_le_sub_of_add_le_add hsum
  have hbdd : BddAbove S :=
    ⟨p ((0 : E) + x₀) - φ 0, by rintro _ ⟨u, rfl⟩; exact hpair u 0⟩
  obtain ⟨c, hc⟩ := IsDedekindComplete.exists_isLUB hne hbdd
  refine ⟨c, fun u ↦ ?_, fun v ↦ ?_⟩
  · have huc : φ u - p ((u : E) - x₀) ≤ c := hc.1 ⟨u, rfl⟩
    exact sub_le_comm.mp huc
  · have hcv : c ≤ p ((v : E) + x₀) - φ v := hc.2 (by rintro _ ⟨u, rfl⟩; exact hpair u v)
    exact add_le_of_le_sub_left hcv

private lemma dominated_supSpanSingleton {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    [IsDedekindComplete F] (p : E → F) (hp : PaperLib.Subadditive.IsSublinearMap p)
    (φ : E →ₗ.[ℝ] F) (hφ : ∀ y : φ.domain, φ y ≤ p y) {x₀ : E} (hx₀ : x₀ ∉ φ.domain) :
    ∃ c : F, ∀ z : (φ.supSpanSingleton x₀ c hx₀).domain,
      φ.supSpanSingleton x₀ c hx₀ z ≤ p z := by
  obtain ⟨c, hle_neg, hle_pos⟩ := exists_between_of_sublinear_step p hp φ hφ x₀
  refine ⟨c, fun z ↦ ?_⟩
  rcases Submodule.mem_sup.mp z.2 with ⟨y, hy, w, hw, hyw⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
  have hz_eq : z = ⟨y + t • x₀, Submodule.mem_sup.mpr
      ⟨y, hy, t • x₀, Submodule.mem_span_singleton.mpr ⟨t, rfl⟩, rfl⟩⟩ := Subtype.ext hyw.symm
  rw [hz_eq, LinearPMap.supSpanSingleton_apply_mk φ x₀ c hx₀ y hy t]
  change φ ⟨y, hy⟩ + t • c ≤ p (y + t • x₀)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · let s : ℝ := -t
    have hs : 0 < s := neg_pos.mpr ht
    have hstep := hle_neg (s⁻¹ • ⟨y, hy⟩)
    have hsmul : s • (φ (s⁻¹ • ⟨y, hy⟩) - c) ≤ s • p ((s⁻¹ • y) - x₀) :=
      smul_le_smul_of_nonneg_left hstep hs.le
    have hlhs : s • (φ (s⁻¹ • ⟨y, hy⟩) - c) = φ ⟨y, hy⟩ + t • c := by
      rw [smul_sub, φ.map_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, sub_eq_add_neg,
        ← neg_smul]
      dsimp only [s]
      rw [neg_neg]
    have hrhs : s • p ((s⁻¹ • y) - x₀) = p (y + t • x₀) := by
      rw [← hp.map_smul_of_nonneg hs.le, smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
        sub_eq_add_neg, ← neg_smul]
      dsimp only [s]
      rw [neg_neg]
    exact hlhs ▸ hrhs ▸ hsmul
  · simpa only [zero_smul, add_zero] using hφ ⟨y, hy⟩
  · have hstep := hle_pos (t⁻¹ • ⟨y, hy⟩)
    have hsmul : t • (φ (t⁻¹ • ⟨y, hy⟩) + c) ≤ t • p ((t⁻¹ • y) + x₀) :=
      smul_le_smul_of_nonneg_left hstep ht.le
    have hlhs : t • (φ (t⁻¹ • ⟨y, hy⟩) + c) = φ ⟨y, hy⟩ + t • c := by
      rw [smul_add, φ.map_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have hrhs : t • p ((t⁻¹ • y) + x₀) = p (y + t • x₀) := by
      rw [← hp.map_smul_of_nonneg ht.le, smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    exact hlhs ▸ hrhs ▸ hsmul

/-- **Hahn–Banach–Kantorovich Extension Theorem**: if `F` is a Dedekind complete real vector
lattice, `M` is a subspace of a real vector space `E`, `p : E → F` is sublinear, and
`f : M →ₗ[ℝ] F` satisfies `f x ≤ p x` for all `x ∈ M`, then `f` extends to a global linear map
`g : E →ₗ[ℝ] F` such that `g x ≤ p x` for all `x : E`. -/
theorem exists_extension_of_le_sublinear {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    [IsDedekindComplete F]
    (M : Submodule ℝ E) (f : M →ₗ[ℝ] F) (p : E → F)
    (hp : PaperLib.Subadditive.IsSublinearMap p) (hdom : ∀ x : M, f x ≤ p x) :
    ∃ g : E →ₗ[ℝ] F, (∀ x : M, g x = f x) ∧ ∀ x : E, g x ≤ p x := by
  let S : Set (E →ₗ.[ℝ] F) := {φ : E →ₗ.[ℝ] F | ∀ x : φ.domain, φ x ≤ p x}
  let φ₀ : E →ₗ.[ℝ] F := ⟨M, f⟩
  have hφ₀ : φ₀ ∈ S := fun x ↦ hdom x
  have hSc : ∀ c, c ⊆ S → IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hc_sub hc_chain y hy
    have hcd : DirectedOn (· ≤ ·) c := hc_chain.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun z hz ↦ LinearPMap.le_sSup hcd hz⟩
    intro x
    obtain ⟨ψ, hψc, hxψ⟩ := (LinearPMap.mem_domain_sSup_iff ⟨y, hy⟩ hcd).mp x.2
    have h_eq : LinearPMap.sSup c hcd x = ψ ⟨x.1, hxψ⟩ := by
      have hx_sub : x = ⟨x.1, (LinearPMap.le_sSup hcd hψc).1 hxψ⟩ := Subtype.ext rfl
      conv_lhs => rw [hx_sub]
      exact LinearPMap.sSup_apply hcd hψc ⟨x.1, hxψ⟩
    rw [h_eq]
    exact hc_sub hψc ⟨x.1, hxψ⟩
  obtain ⟨q, hφ₀q, hqS, hqmax⟩ := zorn_le_nonempty₀ S hSc φ₀ hφ₀
  have hdom_top : q.domain = ⊤ := by
    by_contra hne
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, x₀ ∉ q.domain := by
      by_contra hall
      push Not at hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨c, hc⟩ := dominated_supSpanSingleton p hp q hqS hx₀
    let r : E →ₗ.[ℝ] F := q.supSpanSingleton x₀ c hx₀
    have hqr : q ≤ r := q.left_le_sup _ _
    have hrq : r ≤ q := hqmax hc hqr
    have hx₀_mem : x₀ ∈ r.domain :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₀)
    exact hx₀ (hrq.1 hx₀_mem)
  let g : E →ₗ[ℝ] F :=
    q.toFun.comp (LinearMap.id.codRestrict q.domain fun _ ↦ hdom_top.symm ▸ trivial)
  refine ⟨g, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h_ext : φ₀ ⟨x.1, x.2⟩ = q ⟨x.1, hφ₀q.1 x.2⟩ := hφ₀q.2 rfl
    have hgq : g x.1 = q ⟨x.1, hφ₀q.1 x.2⟩ := by
      dsimp only [g, LinearMap.comp_apply, LinearMap.codRestrict_apply, LinearMap.id_coe, id]
      congr 1
    exact hgq.trans h_ext.symm
  · dsimp only [g, LinearMap.comp_apply, LinearMap.codRestrict_apply, LinearMap.id_coe, id]
    exact hqS ⟨x, hdom_top.symm ▸ trivial⟩

/-- Symmetric Hahn–Banach–Kantorovich extension: if `p` is sublinear and even (`p (-x) = p x`),
then every linear map `f : M →ₗ[ℝ] F` satisfying `f x ≤ p x` on `M` extends to `g : E →ₗ[ℝ] F`
with `|g x| ≤ p x` for all `x : E`. -/
theorem exists_extension_abs_le_of_even_sublinear {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    [IsDedekindComplete F]
    (M : Submodule ℝ E) (f : M →ₗ[ℝ] F) (p : E → F)
    (hp : PaperLib.Subadditive.IsSublinearMap p) (heven : ∀ x : E, p (-x) = p x)
    (hdom : ∀ x : M, f x ≤ p x) :
    ∃ g : E →ₗ[ℝ] F, (∀ x : M, g x = f x) ∧ ∀ x : E, |g x| ≤ p x := by
  obtain ⟨g, hExt, hle⟩ := exists_extension_of_le_sublinear M f p hp hdom
  refine ⟨g, hExt, fun x ↦ abs_le'.mpr ⟨hle x, ?_⟩⟩
  have hneg : -g x ≤ p x := by
    calc
      -g x = g (-x) := (g.map_neg x).symm
      _ ≤ p (-x) := hle (-x)
      _ = p x := heven x
  exact hneg

end ExtensionTheorem

/-! ### Positive Linear Extension Corollaries -/

section PositiveCorollaries

/-- **Positive-part dominated extension corollary**: if `S : H →ₗ[ℝ] F` is a positive linear map
from a real vector lattice `H` into a Dedekind complete real vector lattice `F`, and
`f : M →ₗ[ℝ] F` satisfies `f x ≤ S x⁺` for all `x ∈ M`, then `f` extends to a positive linear
operator `g : H →ₗ[ℝ] F` satisfying `0 ≤ g y ≤ S y` for all `y ≥ 0` and `g y ≤ S y⁺` for all
`y : H`. -/
theorem exists_linearExtension_between_zero_and_pos {H : Type u} {F : Type v}
    [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H] [Module ℝ H] [PosSMulMono ℝ H]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    [IsDedekindComplete F]
    (S : H →ₗ[ℝ] F) (hS : ∀ x : H, 0 ≤ x → 0 ≤ S x)
    (M : Submodule ℝ H) (f : M →ₗ[ℝ] F) (hdom : ∀ x : M, f x ≤ S (x : H)⁺) :
    ∃ g : H →ₗ[ℝ] F, (∀ x : M, g x = f x) ∧
      (∀ y : H, 0 ≤ y → 0 ≤ g y ∧ g y ≤ S y) ∧ ∀ y : H, g y ≤ S y⁺ := by
  obtain ⟨g, hExt, hle⟩ :=
    exists_extension_of_le_sublinear M f (fun y : H ↦ S y⁺) (isSublinearMap_comp_posPart hS) hdom
  refine ⟨g, hExt, fun y hy ↦ ⟨?_, ?_⟩, hle⟩
  · have hneg_le : g (-y) ≤ S (-y)⁺ := hle (-y)
    have hpos_neg : (-y)⁺ = 0 := posPart_eq_zero.mpr (neg_nonpos.mpr hy)
    rw [hpos_neg, S.map_zero, g.map_neg, neg_nonpos] at hneg_le
    exact hneg_le
  · have hpos_eq : y⁺ = y := posPart_eq_self.mpr hy
    simpa only [hpos_eq] using hle y

/-- **Kantorovich positive linear extension theorem**: if `M` is a majorizing subspace of a real
vector lattice `H` (`∀ y : H, ∃ x : M, y ≤ x`) and `f : M →ₗ[ℝ] F` is a positive linear map into
a Dedekind complete real vector lattice `F`, then `f` extends to a positive linear operator
`g : H →ₗ[ℝ] F`. -/
theorem exists_positive_extension_of_majorizing {H : Type u} {F : Type v}
    [AddCommGroup H] [Preorder H] [IsOrderedAddMonoid H] [Module ℝ H] [PosSMulMono ℝ H]
    [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    [IsDedekindComplete F]
    (M : Submodule ℝ H) (hmaj : ∀ y : H, ∃ x : M, y ≤ (x : H))
    (f : M →ₗ[ℝ] F) (hf : ∀ x : M, 0 ≤ (x : H) → 0 ≤ f x) :
    ∃ g : H →ₗ[ℝ] F, (∀ x : M, g x = f x) ∧ ∀ y : H, 0 ≤ y → 0 ≤ g y := by
  let A (y : H) : Set F := {z : F | ∃ x : M, y ≤ (x : H) ∧ f x = z}
  have hAne : ∀ y : H, (A y).Nonempty := fun y ↦
    let ⟨x, hx⟩ := hmaj y; ⟨f x, x, hx, rfl⟩
  have hAbdd : ∀ y : H, BddBelow (A y) := fun y ↦ by
    obtain ⟨x₀, hx₀⟩ := hmaj (-y)
    refine ⟨-f x₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hsum : (0 : H) ≤ ((x + x₀ : M) : H) := by
      have h1 : -x₀.1 ≤ y := neg_le.mp hx₀
      have h2 : (0 : H) ≤ x.1 + x₀.1 := by
        simpa only [neg_add_cancel] using add_le_add_left (h1.trans hx) x₀.1
      simpa only [Submodule.coe_add] using h2
    have hnn : 0 ≤ f (x + x₀) := hf (x + x₀) hsum
    rw [f.map_add] at hnn
    exact neg_le_iff_add_nonneg.mpr hnn
  let p : H → F := fun y ↦ latticeInf (A y)
  have hp_glb : ∀ y : H, IsGLB (A y) (p y) := fun y ↦ by
    obtain ⟨l, hl⟩ := IsDedekindComplete.exists_isGLB (hAne y) (hAbdd y)
    exact isGLB_latticeInf ⟨l, hl⟩
  have hp_sub : PaperLib.Subadditive.IsSublinearMap p := by
    refine PaperLib.Subadditive.isSublinearMap_iff.mpr ⟨fun y₁ y₂ ↦ ?_, fun r hr y ↦ ?_⟩
    · have hstep₁ : ∀ x₂ : M, y₂ ≤ (x₂ : H) → p (y₁ + y₂) - f x₂ ≤ p y₁ := fun x₂ hx₂ ↦
        (hp_glb y₁).2 <| by
          rintro _ ⟨x₁, hx₁, rfl⟩
          have hmem : f (x₁ + x₂) ∈ A (y₁ + y₂) :=
            ⟨x₁ + x₂, by simpa only [Submodule.coe_add] using add_le_add hx₁ hx₂, rfl⟩
          have hle := (hp_glb (y₁ + y₂)).1 hmem
          rw [f.map_add] at hle
          exact sub_le_iff_le_add.mpr hle
      have hstep₂ : p (y₁ + y₂) - p y₁ ≤ p y₂ :=
        (hp_glb y₂).2 <| by
          rintro _ ⟨x₂, hx₂, rfl⟩
          exact sub_le_comm.mp (hstep₁ x₂ hx₂)
      exact sub_le_iff_le_add'.mp hstep₂
    · rcases hr.eq_or_lt with rfl | hrpos
      · rw [zero_smul, zero_smul]
        refine (hp_glb 0).unique ⟨?_, fun b hb ↦ hb ⟨0, le_rfl, f.map_zero⟩⟩
        rintro _ ⟨x, hx, rfl⟩
        exact hf x hx
      · have himg : A (r • y) = (r • ·) '' A y := by
          ext z
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨f (r⁻¹ • x), ⟨r⁻¹ • x, ?_, rfl⟩, ?_⟩
            · have hmul := smul_le_smul_of_nonneg_left hx (inv_pos.mpr hrpos).le
              simpa only [Submodule.coe_smul, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
                using hmul
            · dsimp only
              rw [f.map_smul, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨r • x, ?_, f.map_smul r x⟩
            simpa only [Submodule.coe_smul] using smul_le_smul_of_nonneg_left hx hrpos.le
        have hglb_smul : IsGLB (A (r • y)) (r • p y) :=
          himg ▸ isGLB_image_smul_of_pos hrpos (hp_glb y)
        exact (hp_glb (r • y)).unique hglb_smul
  have hdom : ∀ x : M, f x ≤ p x := fun x ↦
    (hp_glb (x : H)).2 <| by
      rintro _ ⟨x', hx', rfl⟩
      have hsub : 0 ≤ ((x' - x : M) : H) := sub_nonneg.mpr hx'
      have hnn := hf (x' - x) hsub
      rw [f.map_sub, sub_nonneg] at hnn
      exact hnn
  obtain ⟨g, hExt, hle⟩ := exists_extension_of_le_sublinear M f p hp_sub hdom
  refine ⟨g, hExt, fun y hy ↦ ?_⟩
  have hneg_mem : (0 : F) ∈ A (-y) := ⟨0, neg_nonpos.mpr hy, f.map_zero⟩
  have hp_neg_nonpos : p (-y) ≤ 0 := (hp_glb (-y)).1 hneg_mem
  have hg_neg : -g y ≤ 0 := by
    calc
      -g y = g (-y) := (g.map_neg y).symm
      _ ≤ p (-y) := hle (-y)
      _ ≤ 0 := hp_neg_nonpos
  exact neg_nonpos.mp hg_neg

end PositiveCorollaries

/-! ### Non-Vacuity, Non-Examples, and Sharpness Counterexample -/

section Witnesses

/-- Positive non-vacuity witness: on `E = ℝ × ℝ` and `F = ℝ × ℝ`, the proper nontrivial subspace
`M = ℝ ∙ (1, 0)` with `f (t, 0) = (t, t)` and the genuinely nonlinear sublinear map
`p (a, b) = (|a| + |b|, a⁺ + b⁺)` satisfies all hypotheses of
`VectorLattice.exists_extension_of_le_sublinear` and admits an explicit dominated linear
extension. -/
theorem exists_extension_of_le_sublinear_prod_real_witness :
    ∃ (M : Submodule ℝ (ℝ × ℝ)) (f : M →ₗ[ℝ] ℝ × ℝ) (p : (ℝ × ℝ) → (ℝ × ℝ)),
      M ≠ ⊥ ∧ M ≠ ⊤ ∧ f ≠ 0 ∧ PaperLib.Subadditive.IsSublinearMap p ∧
      (¬ ∃ T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), p = T) ∧ (∀ x : M, f x ≤ p x) ∧
      ∃ g : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), (∀ x : M, g x = f x) ∧ ∀ x : ℝ × ℝ, g x ≤ p x := by
  let M : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((1, 0) : ℝ × ℝ)}
  let f : M →ₗ[ℝ] (ℝ × ℝ) :=
    ((LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)).comp M.subtype
  let p : (ℝ × ℝ) → (ℝ × ℝ) := fun x ↦ (|x.1| + |x.2|, x.1⁺ + x.2⁺)
  have hMbot : M ≠ ⊥ := fun h ↦ by
    have hmem : ((1, 0) : ℝ × ℝ) ∈ M := Submodule.subset_span (Set.mem_singleton _)
    rw [h, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  have hMtop : M ≠ ⊤ := fun h ↦ by
    have hmem : ((0, 1) : ℝ × ℝ) ∈ M := h ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congrArg Prod.snd hr
    simp only [Prod.smul_snd, smul_eq_mul, mul_zero] at h1
    exact zero_ne_one h1
  have hfne : f ≠ 0 := fun h ↦ by
    let v : M := ⟨(1, 0), Submodule.subset_span (Set.mem_singleton _)⟩
    have hv := DFunLike.congr_fun h v
    simp only [f, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.prod_apply,
      LinearMap.zero_apply, v] at hv
    exact one_ne_zero (congrArg Prod.fst hv)
  have hp : PaperLib.Subadditive.IsSublinearMap p := by
    refine PaperLib.Subadditive.isSublinearMap_iff.mpr
      ⟨fun x y ↦ ⟨?_, ?_⟩, fun r hr x ↦ Prod.ext ?_ ?_⟩
    · calc
        |x.1 + y.1| + |x.2 + y.2| ≤ (|x.1| + |y.1|) + (|x.2| + |y.2|) :=
          add_le_add (abs_add_le x.1 y.1) (abs_add_le x.2 y.2)
        _ = (|x.1| + |x.2|) + (|y.1| + |y.2|) := by ring
    · calc
        (x.1 + y.1)⁺ + (x.2 + y.2)⁺ ≤ (x.1⁺ + y.1⁺) + (x.2⁺ + y.2⁺) :=
          add_le_add (posPart_add_le x.1 y.1) (posPart_add_le x.2 y.2)
        _ = (x.1⁺ + x.2⁺) + (y.1⁺ + y.2⁺) := by ring
    · simp only [p, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hr]
      ring
    · change ((r • x).1)⁺ + ((r • x).2)⁺ = (r • p x).2
      rw [Prod.smul_fst, Prod.smul_snd, Prod.smul_snd, posPart_smul_of_nonneg hr,
        posPart_smul_of_nonneg hr]
      simp only [p, smul_eq_mul]
      ring
  have hp_not_lin : ¬ ∃ T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), p = T := by
    rintro ⟨T, hT⟩
    have hneg : p (-((1, 0) : ℝ × ℝ)) = -p (1, 0) := by
      rw [hT]; exact T.map_neg (1, 0)
    have h1 := congrArg Prod.fst hneg
    norm_num [p] at h1
  have hdom : ∀ x : M, f x ≤ p x := fun x ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.2
    have hx2 : (x : ℝ × ℝ).2 = 0 := by
      have h := congrArg Prod.snd hr
      simpa using h.symm
    refine ⟨?_, ?_⟩
    · change (x : ℝ × ℝ).1 ≤ |(x : ℝ × ℝ).1| + |(x : ℝ × ℝ).2|
      rw [hx2, abs_zero, add_zero]
      exact le_abs_self _
    · change (x : ℝ × ℝ).1 ≤ (x : ℝ × ℝ).1⁺ + (x : ℝ × ℝ).2⁺
      rw [hx2, posPart_zero, add_zero]
      exact le_posPart _
  exact ⟨M, f, p, hMbot, hMtop, hfne, hp, hp_not_lin, hdom,
    VectorLattice.exists_extension_of_le_sublinear M f p hp hdom⟩

/-- Positive non-vacuity witness for `exists_linearExtension_between_zero_and_pos`: on
`H = ℝ × ℝ` and `F = ℝ × ℝ`, taking `S = id`, `M = ℝ ∙ (1, 1)`, and `f (t, t) = (t / 2, t / 2)`
produces a positive linear extension `0 ≤ g ≤ id`. -/
theorem exists_linearExtension_between_zero_and_pos_prod_real_witness :
    ∃ (S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (M : Submodule ℝ (ℝ × ℝ)) (f : M →ₗ[ℝ] (ℝ × ℝ)),
      (∀ x : ℝ × ℝ, 0 ≤ x → 0 ≤ S x) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ (∀ x : M, f x ≤ S (x : ℝ × ℝ)⁺) ∧
      ∃ g : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), (∀ x : M, g x = f x) ∧
        (∀ y : ℝ × ℝ, 0 ≤ y → 0 ≤ g y ∧ g y ≤ S y) ∧ ∀ y : ℝ × ℝ, g y ≤ S y⁺ := by
  let S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := LinearMap.id
  let M : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((1, 1) : ℝ × ℝ)}
  let f : M →ₗ[ℝ] (ℝ × ℝ) := ((1 / 2 : ℝ) • S).comp M.subtype
  have hS : ∀ x : ℝ × ℝ, 0 ≤ x → 0 ≤ S x := fun _ hx ↦ hx
  have hMbot : M ≠ ⊥ := fun h ↦ by
    have hmem : ((1, 1) : ℝ × ℝ) ∈ M := Submodule.subset_span (Set.mem_singleton _)
    rw [h, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  have hMtop : M ≠ ⊤ := fun h ↦ by
    have hmem : ((1, 0) : ℝ × ℝ) ∈ M := h ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congrArg Prod.fst hr
    have h2 := congrArg Prod.snd hr
    simp only [smul_eq_mul, mul_one, Prod.smul_fst, Prod.smul_snd] at h1 h2
    linarith
  have hdom : ∀ x : M, f x ≤ S (x : ℝ × ℝ)⁺ := fun x ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp x.2
    have hfst : (x : ℝ × ℝ).1 = r := by simpa using (congrArg Prod.fst hr).symm
    have hsnd : (x : ℝ × ℝ).2 = r := by simpa using (congrArg Prod.snd hr).symm
    refine ⟨?_, ?_⟩
    · change (1 / 2 : ℝ) * (x : ℝ × ℝ).1 ≤ (x : ℝ × ℝ).1⁺
      rw [hfst]
      rcases le_total 0 r with hr0 | hr0
      · rw [posPart_eq_self.mpr hr0]; linarith
      · rw [posPart_eq_zero.mpr hr0]; linarith
    · change (1 / 2 : ℝ) * (x : ℝ × ℝ).2 ≤ (x : ℝ × ℝ).2⁺
      rw [hsnd]
      rcases le_total 0 r with hr0 | hr0
      · rw [posPart_eq_self.mpr hr0]; linarith
      · rw [posPart_eq_zero.mpr hr0]; linarith
  exact ⟨S, M, f, hS, hMbot, hMtop, hdom,
    exists_linearExtension_between_zero_and_pos S hS M f hdom⟩

/-- Negative witness: `fun x : ℝ ↦ -|x|` is not sublinear (fails subadditivity). -/
theorem not_isSublinearMap_neg_abs_real :
    ¬ PaperLib.Subadditive.IsSublinearMap (fun x : ℝ ↦ -|x|) := by
  intro h
  have hadd := h.subadditive 1 (-1)
  norm_num at hadd

section SharpnessCounterexample

private abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

private noncomputable def psiSeq (m : ℕ) : C(UnitInterval, ℝ) :=
  ⟨fun s ↦ max 0 (min 1 (((m + 1 : ℝ) * ((s : ℝ) - 1 / 2)))), by fun_prop⟩

private noncomputable def phiSeq (m : ℕ) : C(UnitInterval, ℝ) :=
  ⟨fun s ↦ max 0 (min 1 (1 - ((m + 1 : ℝ) * (1 / 2 - (s : ℝ))))), by fun_prop⟩

private lemma psiSeq_apply (m : ℕ) (s : UnitInterval) :
    psiSeq m s = max 0 (min 1 (((m + 1 : ℝ) * ((s : ℝ) - 1 / 2)))) := rfl

private lemma phiSeq_apply (m : ℕ) (s : UnitInterval) :
    phiSeq m s = max 0 (min 1 (1 - ((m + 1 : ℝ) * (1 / 2 - (s : ℝ))))) := rfl

private lemma psiSeq_nonneg (m : ℕ) (s : UnitInterval) : 0 ≤ psiSeq m s := le_max_left _ _

private lemma psiSeq_le_one (m : ℕ) (s : UnitInterval) : psiSeq m s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma phiSeq_nonneg (m : ℕ) (s : UnitInterval) : 0 ≤ phiSeq m s := le_max_left _ _

private lemma phiSeq_le_one (m : ℕ) (s : UnitInterval) : phiSeq m s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma psiSeq_eq_zero_of_le (m : ℕ) {s : UnitInterval} (hs : (s : ℝ) ≤ 1 / 2) :
    psiSeq m s = 0 := by
  rw [psiSeq_apply, max_eq_left]
  refine (min_le_right _ _).trans ?_
  have hm : (0 : ℝ) ≤ m + 1 := by positivity
  nlinarith

private lemma phiSeq_eq_one_of_ge (m : ℕ) {s : UnitInterval} (hs : 1 / 2 ≤ (s : ℝ)) :
    phiSeq m s = 1 := by
  rw [phiSeq_apply]
  have hm : (0 : ℝ) ≤ m + 1 := by positivity
  have hge : 1 ≤ 1 - ((m + 1 : ℝ) * (1 / 2 - (s : ℝ))) := by nlinarith
  rw [min_eq_left hge, max_eq_right zero_le_one]

private lemma psiSeq_le_phiSeq (m : ℕ) (s : UnitInterval) : psiSeq m s ≤ phiSeq m s := by
  rcases le_total (s : ℝ) (1 / 2) with hs | hs
  · rw [psiSeq_eq_zero_of_le m hs]
    exact phiSeq_nonneg m s
  · rw [phiSeq_eq_one_of_ge m hs]
    exact psiSeq_le_one m s

private noncomputable def coordGauge (m : ℕ) (a : ℝ) : C(UnitInterval, ℝ) :=
  a⁺ • (-psiSeq m) + a⁻ • phiSeq m

private lemma coordGauge_zero (m : ℕ) : coordGauge m 0 = 0 := by
  simp [coordGauge]

private lemma coordGauge_add_le (m : ℕ) (a b : ℝ) :
    coordGauge m (a + b) ≤ coordGauge m a + coordGauge m b := by
  intro s
  change (a + b)⁺ * (-psiSeq m s) + (a + b)⁻ * phiSeq m s ≤
    (a⁺ * (-psiSeq m s) + a⁻ * phiSeq m s) + (b⁺ * (-psiSeq m s) + b⁻ * phiSeq m s)
  have hpos : (a + b)⁺ ≤ a⁺ + b⁺ := posPart_add_le a b
  have hsub : (a⁺ + b⁺) - (a + b)⁺ = (a⁻ + b⁻) - (a + b)⁻ := by
    linarith [posPart_sub_negPart a, posPart_sub_negPart b, posPart_sub_negPart (a + b)]
  have hsub' : (a⁻ + b⁻) - (a + b)⁻ = (a⁺ + b⁺) - (a + b)⁺ := hsub.symm
  have hdiff : ((a⁺ * (-psiSeq m s) + a⁻ * phiSeq m s) +
      (b⁺ * (-psiSeq m s) + b⁻ * phiSeq m s)) -
      ((a + b)⁺ * (-psiSeq m s) + (a + b)⁻ * phiSeq m s) =
      ((a⁺ + b⁺) - (a + b)⁺) * (phiSeq m s - psiSeq m s) := by
    linear_combination (phiSeq m s) * hsub'
  have hnn : 0 ≤ ((a⁺ + b⁺) - (a + b)⁺) * (phiSeq m s - psiSeq m s) :=
    mul_nonneg (sub_nonneg.mpr hpos) (sub_nonneg.mpr (psiSeq_le_phiSeq m s))
  linarith

private lemma coordGauge_smul_of_nonneg (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    coordGauge m (r * a) = r • coordGauge m a := by
  ext s
  change (r * a)⁺ * (-psiSeq m s) + (r * a)⁻ * phiSeq m s =
    r * (a⁺ * (-psiSeq m s) + a⁻ * phiSeq m s)
  have hp : (r * a)⁺ = r * a⁺ := posPart_smul_of_nonneg hr a
  have hn : (r * a)⁻ = r * a⁻ := negPart_smul_of_nonneg hr a
  rw [hp, hn]
  ring

private lemma finsupp_sum_coordGauge_eq_finset {u : ℕ →₀ ℝ} {s : Finset ℕ}
    (hs : u.support ⊆ s) : u.sum coordGauge = ∑ m ∈ s, coordGauge m (u m) :=
  Finset.sum_subset hs fun m _ hm ↦ by
    rw [Finsupp.notMem_support_iff.mp hm, coordGauge_zero]

private lemma finsupp_sum_coordGauge_apply (u : ℕ →₀ ℝ) (s : UnitInterval) :
    (u.sum coordGauge) s = u.sum (fun m a ↦ coordGauge m a s) := by
  dsimp only [Finsupp.sum]
  induction u.support using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContinuousMap.add_apply, ih]

private lemma real_posPart_ge_mul_of_nonneg_le_one (A c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    A * c ≤ A⁺ := by
  rcases le_total 0 A with hA | hA
  · exact (mul_le_of_le_one_right hA hc1).trans (le_posPart A)
  · exact (mul_nonpos_of_nonpos_of_nonneg hA hc0).trans (posPart_nonneg A)

/-- **Sharpness counterexample**: Dedekind completeness of the codomain `F` cannot be dropped
from `VectorLattice.exists_extension_of_le_sublinear`. With `F = C([0, 1], ℝ)`,
`E = (ℕ →₀ ℝ) × ℝ`, `M = (ℕ →₀ ℝ) × {0}`, `f = 0`, and
`p (u, t) = (t + ∑ m, u m)⁺ • 1 + ∑ m, (u m⁺ • (-ψ_m) + u m⁻ • φ_m)`, `p` is sublinear,
`f ≤ p` on `M`, yet no dominated linear extension exists (and `F` is not Dedekind complete). -/
theorem exists_not_isDedekindComplete_not_exists_extension_of_le_sublinear :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E)
      (F : Type) (_ : AddCommGroup F) (_ : Lattice F) (_ : IsOrderedAddMonoid F)
      (_ : Module ℝ F) (_ : PosSMulMono ℝ F)
      (M : Submodule ℝ E) (f : M →ₗ[ℝ] F) (p : E → F),
      ¬ IsDedekindComplete F ∧ PaperLib.Subadditive.IsSublinearMap p ∧ (∀ x : M, f x ≤ p x) ∧
        ¬ ∃ g : E →ₗ[ℝ] F, (∀ x : M, g x = f x) ∧ ∀ x : E, g x ≤ p x := by
  let instPosSMul : PosSMulMono ℝ C(UnitInterval, ℝ) :=
    ⟨fun _ hr _ _ h s ↦ mul_le_mul_of_nonneg_left (h s) hr⟩
  let E := (ℕ →₀ ℝ) × ℝ
  let M : Submodule ℝ E := LinearMap.ker (LinearMap.snd ℝ (ℕ →₀ ℝ) ℝ)
  let f : M →ₗ[ℝ] C(UnitInterval, ℝ) := 0
  let totalSum : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ u.sum (fun _ a ↦ a)
      map_add' := fun u v ↦ Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      map_smul' := fun r u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum, Finsupp.mul_sum]
        rfl }
  let p : E → C(UnitInterval, ℝ) := fun x ↦
    (x.2 + totalSum x.1)⁺ • (1 : C(UnitInterval, ℝ)) + x.1.sum coordGauge
  have hp : PaperLib.Subadditive.IsSublinearMap p := by
    refine PaperLib.Subadditive.isSublinearMap_iff.mpr ⟨fun x y ↦ ?_, fun r hr x ↦ ?_⟩
    · have h1 : (x.2 + y.2 + totalSum (x.1 + y.1))⁺ • (1 : C(UnitInterval, ℝ)) ≤
          (x.2 + totalSum x.1)⁺ • (1 : C(UnitInterval, ℝ)) +
          (y.2 + totalSum y.1)⁺ • (1 : C(UnitInterval, ℝ)) := by
        rw [totalSum.map_add, ← add_smul]
        refine smul_le_smul_of_nonneg_right ?_ (fun _ ↦ zero_le_one)
        have heq : x.2 + y.2 + (totalSum x.1 + totalSum y.1) =
            (x.2 + totalSum x.1) + (y.2 + totalSum y.1) := by ring
        rw [heq]
        exact posPart_add_le _ _
      have h2 : (x.1 + y.1).sum coordGauge ≤ x.1.sum coordGauge + y.1.sum coordGauge := by
        rw [finsupp_sum_coordGauge_eq_finset Finsupp.support_add,
          finsupp_sum_coordGauge_eq_finset Finset.subset_union_left,
          finsupp_sum_coordGauge_eq_finset Finset.subset_union_right, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun m _ ↦ coordGauge_add_le m (x.1 m) (y.1 m)
      change (x.2 + y.2 + totalSum (x.1 + y.1))⁺ • (1 : C(UnitInterval, ℝ)) +
          (x.1 + y.1).sum coordGauge ≤
          ((x.2 + totalSum x.1)⁺ • (1 : C(UnitInterval, ℝ)) + x.1.sum coordGauge) +
          ((y.2 + totalSum y.1)⁺ • (1 : C(UnitInterval, ℝ)) + y.1.sum coordGauge)
      exact (add_le_add h1 h2).trans_eq (add_add_add_comm _ _ _ _)
    · change (r * x.2 + totalSum (r • x.1))⁺ • (1 : C(UnitInterval, ℝ)) +
          (r • x.1).sum coordGauge =
          r • ((x.2 + totalSum x.1)⁺ • (1 : C(UnitInterval, ℝ)) + x.1.sum coordGauge)
      have h1 : (r * x.2 + totalSum (r • x.1))⁺ • (1 : C(UnitInterval, ℝ)) =
          r • ((x.2 + totalSum x.1)⁺ • (1 : C(UnitInterval, ℝ))) := by
        rw [totalSum.map_smul, smul_eq_mul, ← mul_add]
        change (r • (x.2 + totalSum x.1))⁺ • (1 : C(UnitInterval, ℝ)) = _
        rw [posPart_smul_of_nonneg hr, smul_eq_mul, smul_smul]
      have h2 : (r • x.1).sum coordGauge = r • x.1.sum coordGauge := by
        rw [finsupp_sum_coordGauge_eq_finset Finsupp.support_smul,
          finsupp_sum_coordGauge_eq_finset Finset.Subset.rfl, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        exact coordGauge_smul_of_nonneg m hr (x.1 m)
      rw [h1, h2, smul_add]
  have hdom : ∀ x : M, f x ≤ p x := fun x s ↦ by
    have hx2 : (x : E).2 = 0 := x.2
    change (0 : ℝ) ≤ ((x : E).2 + totalSum (x : E).1)⁺ * 1 + ((x : E).1.sum coordGauge) s
    rw [hx2, zero_add, mul_one, finsupp_sum_coordGauge_apply]
    let cs : ℝ := if (1 / 2 : ℝ) ≤ (s : ℝ) then 1 else 0
    have hcs0 : 0 ≤ cs := by dsimp [cs]; split_ifs <;> norm_num
    have hcs1 : cs ≤ 1 := by dsimp [cs]; split_ifs <;> norm_num
    have hq_lb : ∀ m : ℕ, -((x : E).1 m * cs) ≤ coordGauge m ((x : E).1 m) s := fun m ↦ by
      change -((x : E).1 m * cs) ≤
        ((x : E).1 m)⁺ * (-psiSeq m s) + ((x : E).1 m)⁻ * phiSeq m s
      have hle_psi : psiSeq m s ≤ cs := by
        dsimp [cs]; split_ifs with hs
        · exact psiSeq_le_one m s
        · exact (psiSeq_eq_zero_of_le m (not_le.mp hs).le).le
      have hle_phi : cs ≤ phiSeq m s := by
        dsimp [cs]; split_ifs with hs
        · exact (phiSeq_eq_one_of_ge m hs).ge
        · exact phiSeq_nonneg m s
      have h1 : ((x : E).1 m)⁺ * (-cs) ≤ ((x : E).1 m)⁺ * (-psiSeq m s) :=
        mul_le_mul_of_nonneg_left (neg_le_neg hle_psi) (posPart_nonneg _)
      have h2 : ((x : E).1 m)⁻ * cs ≤ ((x : E).1 m)⁻ * phiSeq m s :=
        mul_le_mul_of_nonneg_left hle_phi (negPart_nonneg _)
      have hdecomp : -((x : E).1 m * cs) = ((x : E).1 m)⁺ * (-cs) + ((x : E).1 m)⁻ * cs := by
        linear_combination cs * (posPart_sub_negPart ((x : E).1 m))
      linarith
    have hsum_lb : -(totalSum (x : E).1 * cs) ≤
        (x : E).1.sum (fun m a ↦ coordGauge m a s) := by
      have hneg_sum : -(totalSum (x : E).1 * cs) =
          (x : E).1.sum (fun _ a ↦ -(a * cs)) := by
        change -((∑ m ∈ (x : E).1.support, (x : E).1 m) * cs) =
          ∑ m ∈ (x : E).1.support, -((x : E).1 m * cs)
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [hneg_sum]
      exact Finset.sum_le_sum fun m _ ↦ hq_lb m
    have hpos_lb := real_posPart_ge_mul_of_nonneg_le_one (totalSum (x : E).1) cs hcs0 hcs1
    linarith
  have hno : ¬ ∃ g : E →ₗ[ℝ] C(UnitInterval, ℝ),
      (∀ x : M, g x = f x) ∧ ∀ x : E, g x ≤ p x := by
    rintro ⟨g, hgM, hgle⟩
    let h : C(UnitInterval, ℝ) := g (0, 1)
    have hg_eq : ∀ (u : ℕ →₀ ℝ) (t : ℝ), g (u, t) = t • h := fun u t ↦ by
      have huM : (u, (0 : ℝ)) ∈ M := by simp [M]
      have hsplit : (u, t) = (u, (0 : ℝ)) + t • ((0 : ℕ →₀ ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hsplit, g.map_add, hgM ⟨(u, 0), huM⟩, g.map_smul]
      simp [f, h]
    have h_psi : ∀ m : ℕ, psiSeq m ≤ h := fun m ↦ by
      let em : ℕ →₀ ℝ := Finsupp.single m (1 : ℝ)
      have hbound := hgle (em, -1)
      rw [hg_eq em (-1)] at hbound
      have hsum_em : totalSum em = 1 := by simp [totalSum, em]
      have hq_em : em.sum coordGauge = -psiSeq m := by
        rw [Finsupp.sum_single_index (coordGauge_zero m)]
        simp [coordGauge]
      have hp_em : p (em, -1) = -psiSeq m := by
        simp [p, hsum_em, hq_em]
      rw [hp_em, show (-1 : ℝ) • h = -h by simp] at hbound
      exact neg_le_neg_iff.mp hbound
    have h_phi : ∀ m : ℕ, h ≤ phiSeq m := fun m ↦ by
      let neg_em : ℕ →₀ ℝ := Finsupp.single m (-1 : ℝ)
      have hbound := hgle (neg_em, 1)
      rw [hg_eq neg_em 1] at hbound
      have hsum_em : totalSum neg_em = -1 := by
        dsimp only [totalSum, LinearMap.coe_mk, AddHom.coe_mk, neg_em]
        rw [Finsupp.sum_single_index rfl]
      have hq_em : neg_em.sum coordGauge = phiSeq m := by
        rw [Finsupp.sum_single_index (coordGauge_zero m)]
        simp [coordGauge]
      have hp_em : p (neg_em, 1) = phiSeq m := by
        simp [p, hsum_em, hq_em]
      rw [hp_em, one_smul] at hbound
      exact hbound
    have h_left : ∀ s : UnitInterval, (s : ℝ) < 1 / 2 → h s = 0 := fun s hs ↦ by
      obtain ⟨m, hm⟩ := exists_nat_gt ((1 / 2 - (s : ℝ))⁻¹)
      have hpos : 0 < 1 / 2 - (s : ℝ) := sub_pos.mpr hs
      have hmul : 1 ≤ ((m : ℝ) + 1) * (1 / 2 - (s : ℝ)) := by
        have h1 : (1 / 2 - (s : ℝ))⁻¹ < (m : ℝ) + 1 := lt_trans hm (lt_add_one _)
        exact (inv_le_iff_one_le_mul₀ hpos).mp h1.le
      have hphi0 : phiSeq m s = 0 := by
        rw [phiSeq_apply, max_eq_left]
        exact (min_le_right _ _).trans (by linarith)
      exact le_antisymm ((h_phi m s).trans_eq hphi0)
        ((psiSeq_eq_zero_of_le m hs.le).symm.trans_le (h_psi m s))
    have h_right : ∀ s : UnitInterval, 1 / 2 < (s : ℝ) → h s = 1 := fun s hs ↦ by
      obtain ⟨m, hm⟩ := exists_nat_gt (((s : ℝ) - 1 / 2)⁻¹)
      have hpos : 0 < (s : ℝ) - 1 / 2 := sub_pos.mpr hs
      have hmul : 1 ≤ ((m : ℝ) + 1) * ((s : ℝ) - 1 / 2) := by
        have h1 : ((s : ℝ) - 1 / 2)⁻¹ < (m : ℝ) + 1 := lt_trans hm (lt_add_one _)
        exact (inv_le_iff_one_le_mul₀ hpos).mp h1.le
      have hpsi1 : psiSeq m s = 1 := by
        rw [psiSeq_apply, min_eq_left hmul, max_eq_right zero_le_one]
      exact le_antisymm ((h_phi m s).trans_eq (phiSeq_eq_one_of_ge m hs.le))
        (hpsi1.symm.trans_le (h_psi m s))
    let s₀ : UnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp h.continuous.continuousAt (1 / 2) (by norm_num)
    let ε : ℝ := min (1 / 4) (δ / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hδ)
    have hε_le : ε ≤ 1 / 4 := min_le_left _ _
    have hε_lt : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    let s_neg : UnitInterval := ⟨1 / 2 - ε, by linarith, by linarith⟩
    let s_pos : UnitInterval := ⟨1 / 2 + ε, by linarith, by linarith⟩
    have hdist_neg : dist s_neg s₀ < δ := by
      change |(1 / 2 - ε) - 1 / 2| < δ
      rw [show (1 / 2 - ε) - 1 / 2 = -ε by ring, abs_neg, abs_of_pos hε0]
      exact hε_lt
    have hdist_pos : dist s_pos s₀ < δ := by
      change |(1 / 2 + ε) - 1 / 2| < δ
      rw [show (1 / 2 + ε) - 1 / 2 = ε by ring, abs_of_pos hε0]
      exact hε_lt
    have h_neg_val : h s_neg = 0 := h_left s_neg (by change 1 / 2 - ε < 1 / 2; linarith)
    have h_pos_val : h s_pos = 1 := h_right s_pos (by change 1 / 2 < 1 / 2 + ε; linarith)
    have h1 := hball hdist_neg
    have h2 := hball hdist_pos
    rw [h_neg_val, Real.dist_eq, zero_sub, abs_neg] at h1
    rw [h_pos_val, Real.dist_eq] at h2
    linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).2]
  have hnotDC : ¬ IsDedekindComplete C(UnitInterval, ℝ) := fun hDC ↦
    hno (@VectorLattice.exists_extension_of_le_sublinear E C(UnitInterval, ℝ) _ _ _ _ _ _
      instPosSMul hDC M f p hp hdom)
  exact ⟨E, inferInstance, inferInstance, C(UnitInterval, ℝ), inferInstance, inferInstance,
    inferInstance, inferInstance, instPosSMul, M, f, p, hnotDC, hp, hdom, hno⟩

end SharpnessCounterexample

end Witnesses

end VectorLattice
