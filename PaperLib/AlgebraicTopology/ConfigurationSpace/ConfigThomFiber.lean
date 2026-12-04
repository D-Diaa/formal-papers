module

public import PaperLib.AlgebraicTopology.ConfigurationSpace.ConfigThomModel
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Singular.Relative

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.Compactness.Compact
import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear
import TauCeti.AlgebraicTopology.Singular.ReducedRelative

/-!
# Good-Pair Homology and Equivariant Fiber Local Homology for Labeled Configurations

This module proves, strictly under standard Lean axioms, the two homological-topology steps for the
Thom isomorphism on labeled configuration subquotients $\mathrm{D}_k \mathrm{C}(M; S^n)$:

1. **Good-pair relative homology identification**
   (`reducedSingularHomologyBalancedSubquotientIsoRelative`):
   $\widetilde{H}_m(\mathrm{BalancedSubquotient}(M, n, k); R) \cong
   H_m((S^n)^k \times_{\mathfrak{S}_k} \mathrm{F}(M, k),\,
   \mathrm{FW}_k(S^n) \times_{\mathfrak{S}_k} \mathrm{F}(M, k); R)$
   via a radial sphere deformation retraction and Whitehead's quotient-product lemma.
2. **Equivariant fiber local homology** (`isZero_fiberPair_homology_of_ne`,
   `fiberPairTopHomologyIso`, `fiberPair_topHomology_perm_action`):
   $H_j((S^n)^k, \mathrm{FW}_k(S^n); R) = 0$ for $j \neq kn$,
   $H_{kn}((S^n)^k, \mathrm{FW}_k(S^n); R) \cong R$, and every permutation
   $g \in \mathfrak{S}_k$ acts on degree $kn$ by scalar multiplication by $\mathrm{sgn}(g)^n$.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology.LabeledConfigThom

open CategoryTheory Limits _root_.Topology PaperLib.Topology TauCeti

/-! ### 1. Radial Sphere Deformation and Whitehead's Quotient-Product Lemma -/

private def sphereCutoff (a b s : ℝ) : ℝ :=
  max 0 (min 1 ((s - a) / (b - a)))

private lemma continuous_sphereCutoff (a b : ℝ) : Continuous (sphereCutoff a b) := by
  unfold sphereCutoff
  fun_prop

private lemma sphereCutoff_nonneg (a b s : ℝ) : 0 ≤ sphereCutoff a b s :=
  le_max_left _ _

private lemma sphereCutoff_le_one (a b s : ℝ) : sphereCutoff a b s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma sphereCutoff_eq_zero {a b s : ℝ} (hab : a < b) (hs : s ≤ a) :
    sphereCutoff a b s = 0 := by
  unfold sphereCutoff
  have h1 : (s - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h2 : min 1 ((s - a) / (b - a)) ≤ 0 := (min_le_right _ _).trans h1
  exact max_eq_left h2

private lemma sphereCutoff_eq_one {a b s : ℝ} (hab : a < b) (hs : b ≤ s) :
    sphereCutoff a b s = 1 := by
  unfold sphereCutoff
  have h1 : 1 ≤ (s - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_left h1]
  exact max_eq_right zero_le_one

private def sphereCoord0 (n : ℕ) (v : UnitSphere n) : ℝ :=
  (v.1 : EuclideanSpace ℝ (Fin (n + 1))) 0

private lemma continuous_sphereCoord0 (n : ℕ) : Continuous (sphereCoord0 n) :=
  (PiLp.continuous_apply 2 _ (0 : Fin (n + 1))).comp continuous_subtype_val

private lemma sphereCoord0_abs_le_one (n : ℕ) (v : UnitSphere n) :
    |sphereCoord0 n v| ≤ 1 := by
  have h1 : ‖(v.1 : EuclideanSpace ℝ (Fin (n + 1))) 0‖ ≤ ‖v.1‖ :=
    PiLp.norm_apply_le v.1 0
  have h2 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  simpa [sphereCoord0, Real.norm_eq_abs, h2] using h1

private lemma inner_unitSpherePointed (n : ℕ) (v : UnitSphere n) :
    inner ℝ v.1 (PaperLib.AlgebraicTopology.unitSpherePointed n).1 = sphereCoord0 n v := by
  rw [PaperLib.AlgebraicTopology.unitSpherePointed_val]
  simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  rfl

private def sphereDeformVec (n : ℕ) (a b : ℝ) (t : unitInterval) (v : UnitSphere n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  let lam := (t : ℝ) * sphereCutoff a b (sphereCoord0 n v)
  (1 - lam) • v.1 + lam • (PaperLib.AlgebraicTopology.unitSpherePointed n).1

private lemma norm_sq_sphereDeformVec (n : ℕ) (a b : ℝ) (t : unitInterval) (v : UnitSphere n) :
    ‖sphereDeformVec n a b t v‖ ^ 2 =
      1 - 2 * ((t : ℝ) * sphereCutoff a b (sphereCoord0 n v)) *
        (1 - (t : ℝ) * sphereCutoff a b (sphereCoord0 n v)) * (1 - sphereCoord0 n v) := by
  set lam := (t : ℝ) * sphereCutoff a b (sphereCoord0 n v)
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hx : ‖(PaperLib.AlgebraicTopology.unitSpherePointed n).1‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (PaperLib.AlgebraicTopology.unitSpherePointed n).2
  have hinner : inner ℝ v.1 (PaperLib.AlgebraicTopology.unitSpherePointed n).1 = sphereCoord0 n v :=
    inner_unitSpherePointed n v
  change ‖(1 - lam) • v.1 + lam • (PaperLib.AlgebraicTopology.unitSpherePointed n).1‖ ^ 2 = _
  rw [norm_add_sq_real, norm_smul, norm_smul, hv, hx, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, hinner]
  ring

private lemma sphereDeformVec_ne_zero (n : ℕ) {a b : ℝ} (ha : -1 < a) (hab : a < b)
    (t : unitInterval) (v : UnitSphere n) :
    sphereDeformVec n a b t v ≠ 0 := by
  intro h0
  have hsq := norm_sq_sphereDeformVec n a b t v
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  set lam := (t : ℝ) * sphereCutoff a b (sphereCoord0 n v)
  have hlam0 : 0 ≤ lam := mul_nonneg t.2.1 (sphereCutoff_nonneg a b _)
  have hlam1 : lam ≤ 1 := by
    calc lam ≤ 1 * 1 := mul_le_mul t.2.2 (sphereCutoff_le_one a b _) (sphereCutoff_nonneg a b _)
          zero_le_one
      _ = 1 := one_mul 1
  by_cases hs : sphereCoord0 n v ≤ a
  · have hcut : sphereCutoff a b (sphereCoord0 n v) = 0 := sphereCutoff_eq_zero hab hs
    have : lam = 0 := by simp [lam, hcut]
    rw [this] at hsq
    norm_num at hsq
  · have hs' : a < sphereCoord0 n v := not_le.mp hs
    have hprod : 2 * lam * (1 - lam) ≤ 1 / 2 := by nlinarith [sq_nonneg (lam - 1 / 2)]
    have h1v : 1 - sphereCoord0 n v < 2 := by linarith
    have h1v0 : 0 ≤ 1 - sphereCoord0 n v := by
      have := (abs_le.mp (sphereCoord0_abs_le_one n v)).2; linarith
    have hlt : 2 * lam * (1 - lam) * (1 - sphereCoord0 n v) < 1 := by nlinarith
    linarith

/-- Radial homotopy on `Sⁿ` fixing `x₀ = unitSpherePointed n`, keeping `{v₀ > b}` inside itself
(for `0 ≤ b < 1`, `-1 < a < b`), and contracting `{v₀ ≥ b}` to `x₀` at `t = 1`. -/
private def sphereRadialHomotopy (n : ℕ) {a b : ℝ} (ha : -1 < a) (hab : a < b) :
    C(unitInterval × UnitSphere n, UnitSphere n) where
  toFun tv :=
    ⟨‖sphereDeformVec n a b tv.1 tv.2‖⁻¹ • sphereDeformVec n a b tv.1 tv.2, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sphereDeformVec_ne_zero n ha hab tv.1 tv.2))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hvec : Continuous (fun tv : unitInterval × UnitSphere n ↦
        sphereDeformVec n a b tv.1 tv.2) := by
      unfold sphereDeformVec
      have hlam : Continuous (fun tv : unitInterval × UnitSphere n ↦
          (tv.1 : ℝ) * sphereCutoff a b (sphereCoord0 n tv.2)) :=
        (continuous_subtype_val.comp continuous_fst).mul
          ((continuous_sphereCutoff a b).comp ((continuous_sphereCoord0 n).comp continuous_snd))
      exact ((continuous_const.sub hlam).smul (continuous_subtype_val.comp continuous_snd)).add
        (hlam.smul continuous_const)
    exact ((hvec.norm.inv₀ fun tv ↦
      norm_ne_zero_iff.mpr (sphereDeformVec_ne_zero n ha hab tv.1 tv.2)).smul hvec)

private lemma sphereRadialHomotopy_zero (n : ℕ) {a b : ℝ} (ha : -1 < a) (hab : a < b)
    (v : UnitSphere n) : sphereRadialHomotopy n ha hab (0, v) = v := by
  apply Subtype.ext
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  simp [sphereRadialHomotopy, sphereDeformVec, hv]

private lemma sphereRadialHomotopy_basepoint (n : ℕ) {a b : ℝ} (ha : -1 < a) (hab : a < b)
    (t : unitInterval) :
    sphereRadialHomotopy n ha hab (t, PaperLib.AlgebraicTopology.unitSpherePointed n) =
      PaperLib.AlgebraicTopology.unitSpherePointed n := by
  apply Subtype.ext
  have hx : ‖(PaperLib.AlgebraicTopology.unitSpherePointed n).1‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (PaperLib.AlgebraicTopology.unitSpherePointed n).2
  have hvec : sphereDeformVec n a b t (PaperLib.AlgebraicTopology.unitSpherePointed n) =
      (PaperLib.AlgebraicTopology.unitSpherePointed n).1 := by
    unfold sphereDeformVec
    rw [← add_smul]
    simp
  change ‖sphereDeformVec n a b t (PaperLib.AlgebraicTopology.unitSpherePointed n)‖⁻¹ •
      sphereDeformVec n a b t (PaperLib.AlgebraicTopology.unitSpherePointed n) = _
  rw [hvec, hx, inv_one, one_smul]

private lemma sphereRadialHomotopy_one_of_ge (n : ℕ) {a b : ℝ} (ha : -1 < a) (hab : a < b)
    {v : UnitSphere n} (hv : b ≤ sphereCoord0 n v) :
    sphereRadialHomotopy n ha hab (1, v) = PaperLib.AlgebraicTopology.unitSpherePointed n := by
  apply Subtype.ext
  have hx : ‖(PaperLib.AlgebraicTopology.unitSpherePointed n).1‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (PaperLib.AlgebraicTopology.unitSpherePointed n).2
  have hcut : sphereCutoff a b (sphereCoord0 n v) = 1 := sphereCutoff_eq_one hab hv
  have hvec : sphereDeformVec n a b 1 v = (PaperLib.AlgebraicTopology.unitSpherePointed n).1 := by
    unfold sphereDeformVec
    simp [hcut]
  change ‖sphereDeformVec n a b 1 v‖⁻¹ • sphereDeformVec n a b 1 v = _
  rw [hvec, hx, inv_one, one_smul]

private lemma sphereCoord0_le_sphereRadialHomotopy (n : ℕ) {a b : ℝ} (ha : -1 < a) (hab : a < b)
    (t : unitInterval) {v : UnitSphere n} (hv0 : 0 ≤ sphereCoord0 n v) :
    sphereCoord0 n v ≤ sphereCoord0 n (sphereRadialHomotopy n ha hab (t, v)) := by
  set lam := (t : ℝ) * sphereCutoff a b (sphereCoord0 n v)
  have hlam0 : 0 ≤ lam := mul_nonneg t.2.1 (sphereCutoff_nonneg a b _)
  have hlam1 : lam ≤ 1 := by
    calc lam ≤ 1 * 1 := mul_le_mul t.2.2 (sphereCutoff_le_one a b _) (sphereCutoff_nonneg a b _)
          zero_le_one
      _ = 1 := one_mul 1
  have hv1 : sphereCoord0 n v ≤ 1 := (abs_le.mp (sphereCoord0_abs_le_one n v)).2
  set w := sphereDeformVec n a b t v
  have hw0 : (w : EuclideanSpace ℝ (Fin (n + 1))) 0 = (1 - lam) * sphereCoord0 n v + lam := by
    simp [w, sphereDeformVec, PaperLib.AlgebraicTopology.unitSpherePointed_val,
      EuclideanSpace.single, lam, sphereCoord0]
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sphereDeformVec_ne_zero n ha hab t v)
  have hgoal : sphereCoord0 n (sphereRadialHomotopy n ha hab (t, v)) =
      ((1 - lam) * sphereCoord0 n v + lam) / ‖w‖ := by
    change (‖w‖⁻¹ • w : EuclideanSpace ℝ (Fin (n + 1))) 0 = _
    rw [PiLp.smul_apply, smul_eq_mul, hw0, div_eq_inv_mul]
  rw [hgoal, le_div_iff₀ hwnorm_pos]
  have hsq : (sphereCoord0 n v * ‖w‖) ^ 2 ≤ ((1 - lam) * sphereCoord0 n v + lam) ^ 2 := by
    rw [mul_pow, norm_sq_sphereDeformVec n a b t v]
    have hdiff : ((1 - lam) * sphereCoord0 n v + lam) ^ 2 -
        sphereCoord0 n v ^ 2 * (1 - 2 * lam * (1 - lam) * (1 - sphereCoord0 n v)) =
        lam * (1 - sphereCoord0 n v ^ 2) * (lam + 2 * (1 - lam) * sphereCoord0 n v) := by ring
    have h1 : 0 ≤ 1 - sphereCoord0 n v ^ 2 := by nlinarith
    have h2 : 0 ≤ lam + 2 * (1 - lam) * sphereCoord0 n v := by nlinarith
    have h3 : 0 ≤ lam * (1 - sphereCoord0 n v ^ 2) * (lam + 2 * (1 - lam) * sphereCoord0 n v) :=
      mul_nonneg (mul_nonneg hlam0 h1) h2
    linarith
  have hrhs : 0 ≤ (1 - lam) * sphereCoord0 n v + lam := by nlinarith
  nlinarith [sq_nonneg ((1 - lam) * sphereCoord0 n v + lam - sphereCoord0 n v * ‖w‖)]

/-- Whitehead's lemma: the product of the identity on the compact Hausdorff unit interval with any
quotient map is a quotient map. -/
private lemma isQuotientMap_prodMap_unitInterval {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {q : Y → Z} (hq : IsQuotientMap q) :
    IsQuotientMap (Prod.map (id : unitInterval → unitInterval) q) := by
  refine ⟨⟨TopologicalSpace.ext (funext fun U ↦ propext ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩)⟩,
    Function.surjective_id.prodMap hq.surjective⟩
  · exact hU.preimage (continuous_id.prodMap hq.continuous)
  · change IsOpen (Prod.map id q ⁻¹' U) at hU
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨t₀, z₀⟩ htz
    obtain ⟨y₀, rfl⟩ := hq.surjective z₀
    have hty : (t₀, y₀) ∈ Prod.map id q ⁻¹' U := htz
    obtain ⟨u, v, hu, hv, ht₀u, hy₀v, huv⟩ := isOpen_prod_iff.mp hU t₀ y₀ hty
    obtain ⟨K, hKc, hKnhds, hKu⟩ := exists_compact_subset hu ht₀u
    let S : Set Z := {z | K ×ˢ {z} ⊆ U}
    have hS_open : IsOpen S := by
      rw [← hq.isOpen_preimage]
      rw [isOpen_iff_forall_mem_open]
      intro y hy
      have hKy : K ×ˢ ({y} : Set Y) ⊆ Prod.map id q ⁻¹' U := by
        rintro ⟨t, y'⟩ ⟨htK, hy'⟩
        simp only [Set.mem_singleton_iff] at hy'
        subst hy'
        exact hy ⟨htK, Set.mem_singleton _⟩
      obtain ⟨U', V', hU'o, hV'o, hKU', hyV', hUV'⟩ :=
        generalized_tube_lemma hKc isCompact_singleton hU hKy
      refine ⟨V', fun y' hy' ↦ ?_, hV'o, Set.singleton_subset_iff.mp hyV'⟩
      rintro ⟨t, z'⟩ ⟨htK, hz'⟩
      simp only [Set.mem_singleton_iff] at hz'
      subst hz'
      exact hUV' (a := (t, y')) ⟨hKU' htK, hy'⟩
    refine ⟨interior K ×ˢ S, ?_, isOpen_interior.prod hS_open, ⟨hKnhds, ?_⟩⟩
    · rintro ⟨t, z⟩ ⟨htK, hzS⟩
      exact hzS ⟨interior_subset htK, Set.mem_singleton _⟩
    · rintro ⟨t, z⟩ ⟨htK, hz⟩
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      exact huv (a := (t, y₀)) ⟨hKu htK, hy₀v⟩

/-! ### 2. Good-Pair Relative Homology Identification -/

/-- For any nonempty topological space `Z` with basepoint `z₀`, the relative singular homology
`H_m(Z, {z₀}; R)` is canonically isomorphic to reduced singular homology `H~_m(Z; R)`. -/
private def reducedSingularHomologyIsoPairPoint (R : Type) [CommRing R] (Z : TopCat.{0})
    (z₀ : Z) (m : ℕ) :
    PaperLib.AlgebraicTopology.reducedSingularHomologyMod R Z m ≅
      (TopPair.ofSubset ({z₀} : Set Z)).singularHomology (ModuleCat.of R R) m := by
  let P := TopPair.ofSubset ({z₀} : Set Z)
  have : Unique P.snd := ⟨⟨⟨z₀, rfl⟩⟩, fun ⟨z, hz⟩ ↦ Subtype.ext hz⟩
  cases m with
  | zero =>
    let ι := (reducedSingularHomologyι (ModuleCat.of R R) 0).app Z
    let π : ((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) 0).obj
        (ModuleCat.of R R)).obj Z ⟶ P.singularHomology (ModuleCat.of R R) 0 :=
      P.singularHomologyπ (ModuleCat.of R R) 0
    let ε := Z.singularHomology₀ε (ModuleCat.of R R)
    let s := singularHomology₀Section (ModuleCat.of R R) z₀
    have hεr : (𝟙 _ - ε ≫ s) ≫ ε = 0 := by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc,
        singularHomology₀Section_singularHomology₀ε, Category.comp_id, sub_self]
    let f : PaperLib.AlgebraicTopology.reducedSingularHomologyMod R Z 0 ⟶
        P.singularHomology (ModuleCat.of R R) 0 := ι ≫ π
    let r' : ((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) 0).obj
        (ModuleCat.of R R)).obj Z ⟶
        PaperLib.AlgebraicTopology.reducedSingularHomologyMod R Z 0 :=
      kernel.lift ε (𝟙 _ - ε ≫ s) hεr ≫
        eqToHom (reducedSingularHomologyFunctor_zero_obj (ModuleCat.of R R) Z).symm
    have hr'ι : r' ≫ ι = 𝟙 _ - ε ≫ s := by
      simp only [r', ι, reducedSingularHomologyι_zero_app, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact kernel.lift_ι ε (𝟙 _ - ε ≫ s) hεr
    let pMap : P.snd ⟶ Z := P.map
    have hPmap_r' : ((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) 0).obj
        (ModuleCat.of R R)).map pMap ≫ r' = 0 := by
      have hsec_iso : IsIso (singularHomology₀Section (ModuleCat.of R R) (default : P.snd)) := by
        have hcomp : singularHomology₀Section (ModuleCat.of R R) (default : P.snd) ≫
            P.snd.singularHomology₀ε (ModuleCat.of R R) = 𝟙 _ :=
          singularHomology₀Section_singularHomology₀ε _ _
        have : IsIso (singularHomology₀Section (ModuleCat.of R R) (default : P.snd) ≫
            P.snd.singularHomology₀ε (ModuleCat.of R R)) := by rw [hcomp]; infer_instance
        exact IsIso.of_isIso_comp_right _ (P.snd.singularHomology₀ε (ModuleCat.of R R))
      refine (cancel_mono ι).1 ?_
      rw [zero_comp, Category.assoc, hr'ι]
      refine (cancel_epi (singularHomology₀Section (ModuleCat.of R R) (default : P.snd))).1 ?_
      rw [comp_zero, ← Category.assoc,
        singularHomology₀Section_naturality (ModuleCat.of R R) pMap (default : P.snd)]
      have hdef : pMap (default : P.snd) = z₀ := (default : P.snd).2
      rw [hdef, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
        singularHomology₀Section_singularHomology₀ε, Category.id_comp, sub_self]
    have hEx := P.singularHomology_exact_space (ModuleCat.of R R) 0
    have : Epi (ShortComplex.mk _ _ (P.homologyMap_comp_singularHomologyπ
        (ModuleCat.of R R) 0)).g :=
      inferInstanceAs (Epi (P.singularHomologyπ (ModuleCat.of R R) 0))
    let g : P.singularHomology (ModuleCat.of R R) 0 ⟶
        PaperLib.AlgebraicTopology.reducedSingularHomologyMod R Z 0 :=
      hEx.gIsCokernel.desc (CokernelCofork.ofπ r' hPmap_r')
    have hπg : π ≫ g = r' := hEx.gIsCokernel.fac _ WalkingParallelPair.one
    refine ⟨f, g, ?_, ?_⟩
    · rw [← cancel_mono ι, Category.id_comp]
      change (ι ≫ π) ≫ g ≫ ι = ι
      rw [Category.assoc, ← Category.assoc π g ι, hπg, hr'ι, Preadditive.comp_sub,
        Category.comp_id, ← Category.assoc]
      have hιε : ι ≫ ε = 0 := by
        simp only [ι, ε, reducedSingularHomologyι_zero_app, Category.assoc, kernel.condition,
          comp_zero]
      rw [hιε, zero_comp, sub_zero]
    · have : Epi π := inferInstanceAs (Epi (P.singularHomologyπ (ModuleCat.of R R) 0))
      rw [← cancel_epi π, Category.comp_id, ← Category.assoc, hπg]
      change r' ≫ (ι ≫ π) = π
      rw [← Category.assoc, hr'ι, Preadditive.sub_comp, Category.id_comp, Category.assoc]
      have hsπ : s ≫ π = 0 := by
        have hdef : (P.map : P.snd ⟶ Z) (default : P.snd) = z₀ := (default : P.snd).2
        change singularHomology₀Section (ModuleCat.of R R) z₀ ≫ P.singularHomologyπ _ 0 = 0
        rw [← hdef]
        exact P.singularHomology₀Section_comp_singularHomologyπ (ModuleCat.of R R) (default : P.snd)
      rw [hsπ, comp_zero, sub_zero]
  | succ m =>
    have h1 : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of R R) (m + 1)).obj P.snd) :=
      isZero_reducedSingularHomologyFunctor_of_contractibleSpace (ModuleCat.of R R) P.snd (m + 1)
    have h0 : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of R R) m).obj P.snd) :=
      isZero_reducedSingularHomologyFunctor_of_contractibleSpace (ModuleCat.of R R) P.snd m
    have hπ := P.isIso_singularHomologyπ (ModuleCat.of R R) h1 h0
    exact ((reducedSingularHomologySuccIso (ModuleCat.of R R) m).app Z) ≪≫
      @asIso _ _ _ _ (P.singularHomologyπ (ModuleCat.of R R) (m + 1)) hπ

private def fiberDeformMap (n k : ℕ) {a b : ℝ} (ha : -1 < a) (hab : a < b) :
    C(unitInterval × SphereFiber n k, SphereFiber n k) where
  toFun tf i := sphereRadialHomotopy n ha hab (tf.1, tf.2 i)
  continuous_toFun := continuous_pi fun i ↦
    (sphereRadialHomotopy n ha hab).continuous.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

private lemma fiberDeformMap_smul (n k : ℕ) {a b : ℝ} (ha : -1 < a) (hab : a < b)
    (t : unitInterval) (g : Equiv.Perm (Fin k)) (f : SphereFiber n k) :
    fiberDeformMap n k ha hab (t, g • f) = g • fiberDeformMap n k ha hab (t, f) :=
  funext fun _ ↦ rfl

private def fiberNbhd (n k : ℕ) (b : ℝ) : Set (SphereFiber n k) :=
  {f | ∃ i : Fin k, b < sphereCoord0 n (f i)}

private lemma isOpen_fiberNbhd (n k : ℕ) (b : ℝ) : IsOpen (fiberNbhd n k b) := by
  have heq : fiberNbhd n k b =
      ⋃ i : Fin k, (fun f : SphereFiber n k ↦ sphereCoord0 n (f i)) ⁻¹' Set.Ioi b := by
    ext f; simp [fiberNbhd]
  rw [heq]
  exact isOpen_iUnion fun i ↦
    isOpen_Ioi.preimage ((continuous_sphereCoord0 n).comp (continuous_apply i))

private lemma fatWedge_subset_fiberNbhd (n k : ℕ) {b : ℝ} (hb : b < 1) :
    fatWedge n k ⊆ fiberNbhd n k b := by
  rintro f ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [hi]
  have h1 : sphereCoord0 n (PaperLib.AlgebraicTopology.unitSpherePointed n) = 1 := by
    simp [sphereCoord0, PaperLib.AlgebraicTopology.unitSpherePointed_val]
  linarith

private lemma smul_mem_fiberNbhd_iff {n k : ℕ} {b : ℝ} (g : Equiv.Perm (Fin k))
    {f : SphereFiber n k} : g • f ∈ fiberNbhd n k b ↔ f ∈ fiberNbhd n k b := by
  constructor
  · rintro ⟨i, hi⟩; exact ⟨g⁻¹ i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨g i, by simpa using hi⟩

private lemma fiberDeformMap_zero (n k : ℕ) {a b : ℝ} (ha : -1 < a) (hab : a < b)
    (f : SphereFiber n k) : fiberDeformMap n k ha hab (0, f) = f :=
  funext fun i ↦ sphereRadialHomotopy_zero n ha hab (f i)

private lemma fiberDeformMap_mem_fatWedge (n k : ℕ) {a b : ℝ} (ha : -1 < a) (hab : a < b)
    (t : unitInterval) {f : SphereFiber n k} (hf : f ∈ fatWedge n k) :
    fiberDeformMap n k ha hab (t, f) ∈ fatWedge n k := by
  obtain ⟨i, hi⟩ := hf
  exact ⟨i, by simp [fiberDeformMap, hi, sphereRadialHomotopy_basepoint]⟩

private lemma fiberDeformMap_mem_fiberNbhd (n k : ℕ) {a b : ℝ} (ha : -1 < a) (hab : a < b)
    (hb0 : 0 ≤ b) (t : unitInterval) {f : SphereFiber n k} (hf : f ∈ fiberNbhd n k b) :
    fiberDeformMap n k ha hab (t, f) ∈ fiberNbhd n k b := by
  obtain ⟨i, hi⟩ := hf
  refine ⟨i, lt_of_lt_of_le hi ?_⟩
  exact sphereCoord0_le_sphereRadialHomotopy n ha hab t (by linarith)

private lemma fiberDeformMap_one_mem_fatWedge (n k : ℕ) {a b : ℝ} (ha : -1 < a) (hab : a < b)
    {f : SphereFiber n k} (hf : f ∈ fiberNbhd n k b) :
    fiberDeformMap n k ha hab (1, f) ∈ fatWedge n k := by
  obtain ⟨i, hi⟩ := hf
  exact ⟨i, sphereRadialHomotopy_one_of_ge n ha hab (le_of_lt hi)⟩

/-- **Good-pair relative homology identification**: for `k ≥ 1` and nonempty
`OrderedConfigurationSpace M (Fin k)`, the reduced singular homology of
`BalancedSubquotient M n k` is canonically isomorphic to the relative singular homology of
`(BalancedTotal M n k, balancedSub M n k)`. -/
def reducedSingularHomologyBalancedSubquotientIsoRelative (R : Type) [CommRing R]
    (M : Type) [TopologicalSpace M] (n k m : ℕ)
    [Nonempty (OrderedConfigurationSpace M (Fin k))] (hk : 1 ≤ k) :
    PaperLib.AlgebraicTopology.reducedSingularHomologyMod R
        (TopCat.of (BalancedSubquotient M n k)) m ≅
      (TopPair.ofSubset (X := TopCat.of (BalancedTotal M n k))
        (balancedSub M n k)).singularHomology (ModuleCat.of R R) m := by
  have ha : (-1 : ℝ) < 0 := by norm_num
  have hab : (0 : ℝ) < 1 / 2 := by norm_num
  have hb0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hb1 : (1 / 2 : ℝ) < 1 := by norm_num
  let Q := BalancedTotal M n k
  let Qbar := BalancedSubquotient M n k
  let bp : Qbar := balancedSubquotientBasepoint M n k
  let q : Q → Qbar := balancedSubquotientMk M n k
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  let V : Set Q := balancedTotalMk M n k '' (Prod.fst ⁻¹' fiberNbhd n k (1 / 2))
  have hV_pre : balancedTotalMk M n k ⁻¹' V = Prod.fst ⁻¹' fiberNbhd n k (1 / 2) := by
    ext ⟨f, p⟩
    constructor
    · rintro ⟨⟨f', p'⟩, hf', hEq⟩
      obtain ⟨g, hg⟩ := Quotient.exact hEq
      have h1 : g • f = f' := congrArg Prod.fst hg
      change f ∈ fiberNbhd n k (1 / 2)
      rw [← smul_mem_fiberNbhd_iff g, h1]
      exact hf'
    · intro hf; exact ⟨(f, p), hf, rfl⟩
  have hV_open : IsOpen V := by
    rw [← (isOpenQuotientMap_balancedTotalMk M n k).isQuotientMap.isOpen_preimage, hV_pre]
    exact (isOpen_fiberNbhd n k (1 / 2)).preimage continuous_fst
  have hsubV : balancedSub M n k ⊆ V := by
    rintro _ ⟨⟨f, p⟩, hf, rfl⟩
    exact ⟨(f, p), fatWedge_subset_fiberNbhd n k hb1 hf, rfl⟩
  let Vbar : Set Qbar := q '' V
  have hVbar_pre : q ⁻¹' Vbar = V := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases @Quotient.exact _ (balancedCollapseSetoid M n k) _ _ hyx with rfl | ⟨_, hx⟩
      · exact hy
      · exact hsubV hx
    · intro hx; exact ⟨x, hx, rfl⟩
  have hVbar_open : IsOpen Vbar := by
    rw [← hq.isOpen_preimage, hVbar_pre]; exact hV_open
  have hbpVbar : ({bp} : Set Qbar) ⊆ Vbar := by
    rintro _ rfl
    refine ⟨balancedTotalMk M n k
      (fun _ ↦ PaperLib.AlgebraicTopology.unitSpherePointed n,
        Classical.arbitrary (OrderedConfigurationSpace M (Fin k))), ?_, rfl⟩
    apply hsubV
    rw [balancedTotalMk_mem_balancedSub_iff]
    exact ⟨⟨0, by omega⟩, rfl⟩
  have hbp_closed : IsClosed ({bp} : Set Qbar) := by
    rw [← hq.isClosed_preimage]
    have : q ⁻¹' {bp} = balancedSub M n k := by
      ext x; exact balancedSubquotientMk_eq_basepoint_iff M n k hk x
    rw [this]
    exact isClosed_balancedSub M n k
  let HtotRaw : C(unitInterval × (SphereFiber n k × OrderedConfigurationSpace M (Fin k)), Q) :=
    ⟨fun x ↦ balancedTotalMk M n k (fiberDeformMap n k ha hab (x.1, x.2.1), x.2.2),
      continuous_quotient_mk'.comp
        (((fiberDeformMap n k ha hab).continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))⟩
  have hquotProd₁ : IsQuotientMap (Prod.map (id : unitInterval → unitInterval)
      (balancedTotalMk M n k)) :=
    isQuotientMap_prodMap_unitInterval (isOpenQuotientMap_balancedTotalMk M n k).isQuotientMap
  have hHtotFun : ∀ x : unitInterval × Q, ∃! y : Q, ∀ tx,
      Prod.map id (balancedTotalMk M n k) tx = x → HtotRaw tx = y := by
    rintro ⟨t, a⟩
    induction a using Quotient.inductionOn' with
    | h fp =>
      refine ⟨HtotRaw (t, fp), ?_, fun y hy ↦ (hy (t, fp) rfl).symm⟩
      rintro ⟨t', fp'⟩ hEq
      have ht : t' = t := (Prod.mk.inj hEq).1
      subst t'
      obtain ⟨g, hg⟩ := Quotient.exact (Prod.mk.inj hEq).2
      have h1 : g • fp.1 = fp'.1 := congrArg Prod.fst hg
      have h2 : g • fp.2 = fp'.2 := congrArg Prod.snd hg
      apply @Quotient.sound _ (MulAction.orbitRel (Equiv.Perm (Fin k)) _)
      refine ⟨g, Prod.ext ?_ h2⟩
      change g • fiberDeformMap n k ha hab (t, fp.1) = fiberDeformMap n k ha hab (t, fp'.1)
      rw [← fiberDeformMap_smul, h1]
  let HtotMap : unitInterval × Q → Q := fun x ↦ (hHtotFun x).choose
  have hHtotMap_eq :
      ∀ (t : unitInterval) (fp : SphereFiber n k × OrderedConfigurationSpace M (Fin k)),
      HtotMap (t, balancedTotalMk M n k fp) =
        balancedTotalMk M n k (fiberDeformMap n k ha hab (t, fp.1), fp.2) :=
    fun t fp ↦ ((hHtotFun (t, balancedTotalMk M n k fp)).choose_spec.1 (t, fp) rfl).symm
  have hHtot_cont : Continuous HtotMap := by
    rw [hquotProd₁.continuous_iff]
    convert HtotRaw.continuous using 1
    ext ⟨t, fp⟩
    exact hHtotMap_eq t fp
  let ρQ : TopCat.of Q ⟶ TopCat.of Q :=
    TopCat.ofHom ⟨fun a ↦ HtotMap (1, a), hHtot_cont.comp (continuous_const.prodMk continuous_id)⟩
  let HQ : (TopCat.Hom.hom (𝟙 (TopCat.of Q))).Homotopy ρQ.hom :=
    { toFun := HtotMap
      continuous_toFun := hHtot_cont
      map_zero_left := fun a ↦ by
        induction a using Quotient.inductionOn' with
        | h fp =>
          change HtotMap (0, balancedTotalMk M n k fp) = balancedTotalMk M n k fp
          rw [hHtotMap_eq, fiberDeformMap_zero]
      map_one_left := fun _ ↦ rfl }
  have hHQ_sub : ∀ (t : unitInterval) (a : Q),
      a ∈ balancedSub M n k → HQ (t, a) ∈ balancedSub M n k := by
    intro t a ha'
    induction a using Quotient.inductionOn' with
    | h fp =>
      change HtotMap (t, balancedTotalMk M n k fp) ∈ balancedSub M n k
      rw [hHtotMap_eq, balancedTotalMk_mem_balancedSub_iff]
      exact fiberDeformMap_mem_fatWedge n k ha hab t
        ((balancedTotalMk_mem_balancedSub_iff fp).mp ha')
  have hHQ_V : ∀ (t : unitInterval) (a : Q), a ∈ V → HQ (t, a) ∈ V := by
    intro t a ha'
    induction a using Quotient.inductionOn' with
    | h fp =>
      change HtotMap (t, balancedTotalMk M n k fp) ∈ V
      rw [hHtotMap_eq]
      have hf : fp.1 ∈ fiberNbhd n k (1 / 2) := by
        have : fp ∈ balancedTotalMk M n k ⁻¹' V := ha'
        rwa [hV_pre] at this
      exact ⟨(fiberDeformMap n k ha hab (t, fp.1), fp.2),
        fiberDeformMap_mem_fiberNbhd n k ha hab hb0 t hf, rfl⟩
  have hρQ : Set.MapsTo ρQ V (balancedSub M n k) := by
    intro a ha'
    induction a using Quotient.inductionOn' with
    | h fp =>
      change HtotMap (1, balancedTotalMk M n k fp) ∈ balancedSub M n k
      rw [hHtotMap_eq, balancedTotalMk_mem_balancedSub_iff]
      have hf : fp.1 ∈ fiberNbhd n k (1 / 2) := by
        have : fp ∈ balancedTotalMk M n k ⁻¹' V := ha'
        rwa [hV_pre] at this
      exact fiberDeformMap_one_mem_fatWedge n k ha hab hf
  have hquotProd₂ : IsQuotientMap (Prod.map (id : unitInterval → unitInterval) q) :=
    isQuotientMap_prodMap_unitInterval hq
  have hHbarFun : ∀ x : unitInterval × Qbar, ∃! y : Qbar, ∀ ta,
      Prod.map id q ta = x → q (HtotMap ta) = y := by
    rintro ⟨t, z⟩
    induction z using Quotient.inductionOn' with
    | h a =>
      refine ⟨q (HtotMap (t, a)), ?_, fun y hy ↦ (hy (t, a) rfl).symm⟩
      rintro ⟨t', a'⟩ hEq
      have ht : t' = t := (Prod.mk.inj hEq).1
      subst t'
      rcases @Quotient.exact _ (balancedCollapseSetoid M n k) _ _ (Prod.mk.inj hEq).2 with
        rfl | ⟨ha', ha⟩
      · rfl
      · exact @Quotient.sound _ (balancedCollapseSetoid M n k) _ _
          (Or.inr ⟨hHQ_sub t a' ha', hHQ_sub t a ha⟩)
  let HbarMap : unitInterval × Qbar → Qbar := fun x ↦ (hHbarFun x).choose
  have hHbarMap_eq : ∀ (t : unitInterval) (a : Q),
      HbarMap (t, q a) = q (HtotMap (t, a)) :=
    fun t a ↦ ((hHbarFun (t, q a)).choose_spec.1 (t, a) rfl).symm
  have hHbar_cont : Continuous HbarMap := by
    rw [hquotProd₂.continuous_iff]
    convert hq.continuous.comp hHtot_cont using 1
    ext ⟨t, a⟩
    exact hHbarMap_eq t a
  let ρQbar : TopCat.of Qbar ⟶ TopCat.of Qbar :=
    TopCat.ofHom ⟨fun z ↦ HbarMap (1, z), hHbar_cont.comp (continuous_const.prodMk continuous_id)⟩
  let HQbar : (TopCat.Hom.hom (𝟙 (TopCat.of Qbar))).Homotopy ρQbar.hom :=
    { toFun := HbarMap
      continuous_toFun := hHbar_cont
      map_zero_left := fun z ↦ by
        induction z using Quotient.inductionOn' with
        | h a =>
          change HbarMap (0, q a) = q a
          rw [hHbarMap_eq]
          exact congrArg q (HQ.map_zero_left a)
      map_one_left := fun _ ↦ rfl }
  have hHQbar_bp : ∀ (t : unitInterval) (z : Qbar), z ∈ ({bp} : Set Qbar) →
      HQbar (t, z) ∈ ({bp} : Set Qbar) := by
    rintro t _ rfl
    change HbarMap (t, bp) = bp
    have hbp_sub : balancedTotalMk M n k
        (fun _ ↦ PaperLib.AlgebraicTopology.unitSpherePointed n,
          Classical.arbitrary (OrderedConfigurationSpace M (Fin k))) ∈ balancedSub M n k := by
      rw [balancedTotalMk_mem_balancedSub_iff]; exact ⟨⟨0, by omega⟩, rfl⟩
    change HbarMap (t, q _) = bp
    rw [hHbarMap_eq, balancedSubquotientMk_eq_basepoint_iff M n k hk]
    exact hHQ_sub t _ hbp_sub
  have hHQbar_Vbar : ∀ (t : unitInterval) (z : Qbar), z ∈ Vbar → HQbar (t, z) ∈ Vbar := by
    rintro t _ ⟨a, haV, rfl⟩
    change HbarMap (t, q a) ∈ Vbar
    rw [hHbarMap_eq]
    exact ⟨HtotMap (t, a), hHQ_V t a haV, rfl⟩
  have hρQbar : Set.MapsTo ρQbar Vbar ({bp} : Set Qbar) := by
    rintro _ ⟨a, haV, rfl⟩
    change HbarMap (1, q a) = bp
    rw [hHbarMap_eq, balancedSubquotientMk_eq_basepoint_iff M n k hk]
    exact hρQ haV
  have hsubV' : Set.MapsTo (𝟙 (TopCat.of Q)) (balancedSub M n k) V := fun _ hx ↦ hsubV hx
  have hbpVbar' : Set.MapsTo (𝟙 (TopCat.of Qbar)) ({bp} : Set Qbar) Vbar := fun _ hx ↦ hbpVbar hx
  let i1 := TopPair.ofSubsetMap (X := TopCat.of Q) (Y := TopCat.of Q) (𝟙 _) hsubV'
  let i2 := TopPair.ofSubsetMap (X := TopCat.of Qbar) (Y := TopCat.of Qbar) (𝟙 _) hbpVbar'
  have hi1 := TopPair.isIso_singularHomologyMap_ofSubsetMap_id_of_homotopy hsubV' HQ hHQ_sub
    hHQ_V hρQ (ModuleCat.of R R) m
  have hi2 := TopPair.isIso_singularHomologyMap_ofSubsetMap_id_of_homotopy hbpVbar' HQbar
    hHQbar_bp hHQbar_Vbar hρQbar (ModuleCat.of R R) m
  have hexc1 := TopPair.isIso_singularHomologyMap_excisionMap_compl (X := TopCat.of Q)
    (ModuleCat.of R R) V (balancedSub M n k)
    (by rw [(isClosed_balancedSub M n k).closure_eq, hV_open.interior_eq]; exact hsubV) m
  have hexc2 := TopPair.isIso_singularHomologyMap_excisionMap_compl (X := TopCat.of Qbar)
    (ModuleCat.of R R) Vbar ({bp} : Set Qbar)
    (by rw [hbp_closed.closure_eq, hVbar_open.interior_eq]; exact hbpVbar) m
  let qRestr : ↥((balancedSub M n k)ᶜ : Set Q) → ↥(({bp} : Set Qbar)ᶜ : Set Qbar) :=
    fun x ↦ ⟨q x.1, fun h ↦ x.2 ((balancedSubquotientMk_eq_basepoint_iff M n k hk x.1).mp h)⟩
  have hqRestr_bij : Function.Bijective qRestr := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      have hqab : q a = q b := congrArg Subtype.val h
      rcases @Quotient.exact _ (balancedCollapseSetoid M n k) _ _ hqab with rfl | ⟨ha', _⟩
      · rfl
      · exact absurd ha' ha
    · rintro ⟨z, hz⟩
      obtain ⟨a, rfl⟩ := hq.surjective z
      exact ⟨⟨a, fun ha ↦ hz ((balancedSubquotientMk_eq_basepoint_iff M n k hk a).mpr ha)⟩, rfl⟩
  have hqRestr_open : IsOpenMap qRestr := by
    intro U hU
    rw [isOpen_induced_iff] at hU ⊢
    obtain ⟨W, hW, rfl⟩ := hU
    refine ⟨q '' (W ∩ (balancedSub M n k)ᶜ), ?_, ?_⟩
    · rw [← hq.isOpen_preimage]
      have hpre : q ⁻¹' (q '' (W ∩ (balancedSub M n k)ᶜ)) = W ∩ (balancedSub M n k)ᶜ := by
        ext a
        constructor
        · rintro ⟨b, ⟨hbW, hbnot⟩, hba⟩
          rcases @Quotient.exact _ (balancedCollapseSetoid M n k) _ _ hba with rfl | ⟨hb', _⟩
          · exact ⟨hbW, hbnot⟩
          · exact absurd hb' hbnot
        · intro ha; exact ⟨a, ha, rfl⟩
      rw [hpre]
      exact hW.inter (isClosed_balancedSub M n k).isOpen_compl
    · ext ⟨z, hz⟩
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨a, ⟨haW, hanot⟩, hqa⟩
        exact ⟨⟨a, hanot⟩, haW, Subtype.ext hqa⟩
      · rintro ⟨⟨a, hanot⟩, haW, hqa⟩
        exact ⟨a, ⟨haW, hanot⟩, congrArg Subtype.val hqa⟩
  let eCompl : ↥((balancedSub M n k)ᶜ : Set Q) ≃ₜ ↥(({bp} : Set Qbar)ᶜ : Set Qbar) := by
    let e := Equiv.ofBijective qRestr hqRestr_bij
    refine
      { toEquiv := e
        continuous_toFun := Continuous.subtype_mk (hq.continuous.comp continuous_subtype_val) _
        continuous_invFun := ?_ }
    rw [continuous_def]
    intro U hU
    change IsOpen (e.symm ⁻¹' U)
    have hpre : e.symm ⁻¹' U = qRestr '' U := by
      ext y
      constructor
      · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩; simpa [e] using hx
    rw [hpre]
    exact hqRestr_open U hU
  let qMap : TopPair.interPair (X := TopCat.of Q) (balancedSub M n k)ᶜ V ⟶
      TopPair.interPair (X := TopCat.of Qbar) ({bp} : Set Qbar)ᶜ Vbar :=
    TopPair.ofSubsetMap (TopCat.ofHom ⟨eCompl, eCompl.continuous⟩) (fun x hx ↦ ⟨x.1, hx, rfl⟩)
  let qMapInv : TopPair.interPair (X := TopCat.of Qbar) ({bp} : Set Qbar)ᶜ Vbar ⟶
      TopPair.interPair (X := TopCat.of Q) (balancedSub M n k)ᶜ V :=
    TopPair.ofSubsetMap (TopCat.ofHom ⟨eCompl.symm, eCompl.symm.continuous⟩) (fun y hy ↦ by
      have h1 : q (eCompl.symm y).1 = y.1 := congrArg Subtype.val (eCompl.apply_symm_apply y)
      change (eCompl.symm y).1 ∈ V
      rw [← hVbar_pre, Set.mem_preimage, h1]
      exact hy)
  let pairIso : TopPair.interPair (X := TopCat.of Q) (balancedSub M n k)ᶜ V ≅
      TopPair.interPair (X := TopCat.of Qbar) ({bp} : Set Qbar)ᶜ Vbar :=
    { hom := qMap
      inv := qMapInv
      hom_inv_id := TopPair.hom_ext_of_fst _ (by
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id]
        refine (congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst _ _)
          (TopPair.ofSubsetMap_fst _ _)).trans ?_
        ext x
        exact eCompl.symm_apply_apply x)
      inv_hom_id := TopPair.hom_ext_of_fst _ (by
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id]
        refine (congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst _ _)
          (TopPair.ofSubsetMap_fst _ _)).trans ?_
        ext y
        exact eCompl.apply_symm_apply y) }
  exact reducedSingularHomologyIsoPairPoint R (TopCat.of Qbar) bp m ≪≫
    @asIso _ _ _ _ (TopPair.singularHomologyMap i2 (ModuleCat.of R R) m) hi2 ≪≫
    (@asIso _ _ _ _ (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of Qbar) ({bp} : Set Qbar)ᶜ Vbar)
      (ModuleCat.of R R) m) hexc2).symm ≪≫
    (TopPair.singularHomologyMapIso (ModuleCat.of R R) pairIso m).symm ≪≫
    @asIso _ _ _ _ (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of Q) (balancedSub M n k)ᶜ V)
      (ModuleCat.of R R) m) hexc1 ≪≫
    (@asIso _ _ _ _ (TopPair.singularHomologyMap i1 (ModuleCat.of R R) m) hi1).symm

/-! ### 3. Equivariant Fiber Local Homology `H_*((Sⁿ)^k, FW_k(Sⁿ); R)` -/

private def puncturedSphereHomeomorph (n : ℕ) :
    ↥(({PaperLib.AlgebraicTopology.unitSpherePointed n}ᶜ : Set (UnitSphere n))) ≃ₜ
      EuclideanSpace ℝ (Fin n) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let s := stereographic' n (PaperLib.AlgebraicTopology.unitSpherePointed n)
  have hsrc : s.source = {PaperLib.AlgebraicTopology.unitSpherePointed n}ᶜ :=
    stereographic'_source _
  have htgt : s.target = Set.univ := stereographic'_target _
  exact
    { toFun := fun x ↦ s x.1
      invFun := fun y ↦ ⟨s.symm y, by rw [← hsrc]; exact s.map_target (by rw [htgt]; trivial)⟩
      left_inv := fun x ↦ Subtype.ext (s.left_inv (by rw [hsrc]; exact x.2))
      right_inv := fun y ↦ s.right_inv (by rw [htgt]; trivial)
      continuous_toFun := s.continuousOn.comp_continuous continuous_subtype_val
        (fun x ↦ by rw [hsrc]; exact x.2)
      continuous_invFun := Continuous.subtype_mk
        (s.continuousOn_symm.comp_continuous continuous_id (fun _ ↦ by rw [htgt]; trivial))
        (fun y ↦ by rw [← hsrc]; exact s.map_target (by rw [htgt]; trivial)) }

private lemma norm_puncturedSphereHomeomorph_le_two_iff (n : ℕ)
    (x : ↥(({PaperLib.AlgebraicTopology.unitSpherePointed n}ᶜ : Set (UnitSphere n)))) :
    ‖puncturedSphereHomeomorph n x‖ ≤ 2 ↔ sphereCoord0 n x.1 ≤ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let x₀ := PaperLib.AlgebraicTopology.unitSpherePointed n
  have hx₀ : ‖x₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp x₀.2
  have hx : ‖x.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.2
  have hnorm_eq : ‖puncturedSphereHomeomorph n x‖ = ‖stereographic hx₀ x.1‖ := by
    change ‖(OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere x₀)).repr
      (stereographic hx₀ x.1)‖ = ‖stereographic hx₀ x.1‖
    exact LinearIsometryEquiv.norm_map _ _
  rw [hnorm_eq]
  have hinner : inner ℝ x₀.1 x.1.1 = sphereCoord0 n x.1 := by
    rw [real_inner_comm]; exact inner_unitSpherePointed n x.1
  have hne : 1 - sphereCoord0 n x.1 ≠ 0 := by
    intro h0
    have h1 : inner ℝ x₀.1 x.1.1 = 1 := by linarith
    have hdiff : ‖x.1.1 - x₀.1‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hx, hx₀, real_inner_comm, h1]; ring
    have heq : x.1.1 = x₀.1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    exact x.2 (Subtype.ext heq)
  have hpos : 0 < 1 - sphereCoord0 n x.1 := by
    have := (abs_le.mp (sphereCoord0_abs_le_one n x.1)).2
    rcases lt_or_eq_of_le this with hlt | heq
    · linarith
    · exfalso; exact hne (by linarith)
  have hproj : ((ℝ ∙ x₀.1)ᗮ.orthogonalProjectionOnto x.1.1 : EuclideanSpace ℝ (Fin (n + 1))) =
      x.1.1 - sphereCoord0 n x.1 • x₀.1 := by
    have hmem : x.1.1 - sphereCoord0 n x.1 • x₀.1 ∈ (ℝ ∙ x₀.1)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [inner_sub_left, real_inner_smul_left, real_inner_comm, hinner,
        real_inner_self_eq_norm_sq, hx₀]
      ring
    have hsum : (x.1.1 - sphereCoord0 n x.1 • x₀.1) + sphereCoord0 n x.1 • x₀.1 = x.1.1 :=
      sub_add_cancel _ _
    have hspan : sphereCoord0 n x.1 • x₀.1 ∈ ℝ ∙ x₀.1 :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hproj' : (ℝ ∙ x₀.1)ᗮ.orthogonalProjectionOnto (x.1.1 - sphereCoord0 n x.1 • x₀.1) =
        ⟨x.1.1 - sphereCoord0 n x.1 • x₀.1, hmem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩
    have hzero : (ℝ ∙ x₀.1)ᗮ.orthogonalProjectionOnto (sphereCoord0 n x.1 • x₀.1) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal]
      rwa [Submodule.orthogonal_orthogonal]
    have hcalc : (ℝ ∙ x₀.1)ᗮ.orthogonalProjectionOnto x.1.1 =
        ⟨x.1.1 - sphereCoord0 n x.1 • x₀.1, hmem⟩ := by
      conv_lhs => rw [← hsum]
      rw [map_add, hproj', hzero, add_zero]
    exact congrArg Subtype.val hcalc
  have hst : (stereographic hx₀ x.1 : EuclideanSpace ℝ (Fin (n + 1))) =
      (2 / (1 - sphereCoord0 n x.1)) • (x.1.1 - sphereCoord0 n x.1 • x₀.1) := by
    rw [stereographic_apply, hinner]
    change (2 / (1 - sphereCoord0 n x.1)) •
        ((ℝ ∙ x₀.1)ᗮ.orthogonalProjectionOnto x.1.1 : EuclideanSpace ℝ (Fin (n + 1))) = _
    rw [hproj]
  have hsq : ‖stereographic hx₀ x.1‖ ^ 2 =
      4 * (1 + sphereCoord0 n x.1) / (1 - sphereCoord0 n x.1) := by
    rw [← Submodule.norm_coe, hst, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      norm_sub_sq_real, hx, norm_smul, hx₀, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, inner_unitSpherePointed]
    have hne2 : (1 - sphereCoord0 n x.1) ≠ 0 := ne_of_gt hpos
    field_simp
    ring
  constructor
  · intro hle
    have h1 : ‖stereographic hx₀ x.1‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (stereographic hx₀ x.1)]
    rw [hsq, div_le_iff₀ hpos] at h1
    linarith
  · intro hle
    have h1 : ‖stereographic hx₀ x.1‖ ^ 2 ≤ 4 := by
      rw [hsq, div_le_iff₀ hpos]
      linarith
    nlinarith [norm_nonneg (stereographic hx₀ x.1)]

/-- The `k`-fold Euclidean space `Fin k → EuclideanSpace ℝ (Fin n)`. -/
private abbrev FiberEuclid (n k : ℕ) : Type :=
  Fin k → EuclideanSpace ℝ (Fin n)

private def fiberEuclidPermCLM (n k : ℕ) (g : Equiv.Perm (Fin k)) :
    FiberEuclid n k →L[ℝ] FiberEuclid n k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y i ↦ y (g⁻¹ i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma det_fiberEuclidPermCLM (n k : ℕ) (g : Equiv.Perm (Fin k)) :
    (fiberEuclidPermCLM n k g).det = ((Equiv.Perm.sign g : ℤ) : ℝ) ^ n := by
  let e : FiberEuclid n k ≃ₗ[ℝ] (Fin k × Fin n → ℝ) :=
    { toFun := fun y p ↦ (y p.1).ofLp p.2
      invFun := fun v i ↦ WithLp.toLp 2 (fun j ↦ v (i, j))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φ : Equiv.Perm (Fin k × Fin n) := Equiv.prodCongr g⁻¹ (Equiv.refl (Fin n))
  have hconj : ∀ y : FiberEuclid n k,
      e (fiberEuclidPermCLM n k g y) = (Matrix.toLin' (φ.permMatrix ℝ)) (e y) := by
    intro y
    rw [Matrix.toLin'_apply, Matrix.permMatrix_mulVec]
    rfl
  have hlin : (e.toLinearMap.comp (fiberEuclidPermCLM n k g : FiberEuclid n k →ₗ[ℝ]
      FiberEuclid n k)).comp e.symm.toLinearMap = Matrix.toLin' (φ.permMatrix ℝ) := by
    refine LinearMap.ext fun v ↦ ?_
    exact hconj (e.symm v)
  have hdet1 : (fiberEuclidPermCLM n k g).det = (Matrix.toLin' (φ.permMatrix ℝ)).det := by
    change LinearMap.det (fiberEuclidPermCLM n k g : FiberEuclid n k →ₗ[ℝ] FiberEuclid n k) = _
    rw [← LinearMap.det_conj (fiberEuclidPermCLM n k g : FiberEuclid n k →ₗ[ℝ] FiberEuclid n k) e]
    change LinearMap.det ((e.toLinearMap.comp (fiberEuclidPermCLM n k g : FiberEuclid n k →ₗ[ℝ]
      FiberEuclid n k)).comp e.symm.toLinearMap) = _
    rw [hlin]
  rw [hdet1, LinearMap.det_toLin', Matrix.det_permutation]
  have hsign : ∀ (σ : Equiv.Perm (Fin k)) (m : ℕ),
      Equiv.Perm.sign (Equiv.prodCongr σ (Equiv.refl (Fin m))) = Equiv.Perm.sign σ ^ m := by
    intro σ m
    induction m with
    | zero =>
      have : Equiv.prodCongr σ (Equiv.refl (Fin 0)) = 1 :=
        Equiv.ext fun ⟨_, j⟩ ↦ j.elim0
      simp [this]
    | succ m ih =>
      let split : (Fin k × Fin (m + 1)) ≃ (Fin k × Fin m) ⊕ Fin k :=
        ((Equiv.prodCongr (Equiv.refl (Fin k))
          (finSuccEquivLast.trans (Equiv.optionEquivSumPUnit.{0} (Fin m)))).trans
          (Equiv.prodSumDistrib (Fin k) (Fin m) PUnit.{1})).trans
          (Equiv.sumCongr (Equiv.refl _) (Equiv.prodPUnit (Fin k)))
      have hconj_perm : split.symm.permCongr
          (Equiv.sumCongr (Equiv.prodCongr σ (Equiv.refl (Fin m))) σ) =
          Equiv.prodCongr σ (Equiv.refl (Fin (m + 1))) := by
        refine Equiv.ext fun ⟨i, j⟩ ↦ ?_
        cases j using Fin.lastCases with
        | last => simp [split, Equiv.permCongr_apply]
        | cast j' => simp [split, Equiv.permCongr_apply]
      have hsign_conj : Equiv.Perm.sign (Equiv.prodCongr σ (Equiv.refl (Fin (m + 1)))) =
          Equiv.Perm.sign (Equiv.sumCongr (Equiv.prodCongr σ (Equiv.refl (Fin m))) σ) := by
        rw [← hconj_perm, Equiv.Perm.sign_permCongr]
      rw [hsign_conj, Equiv.Perm.sign_sumCongr, ih, pow_succ]
  rw [hsign g⁻¹ n]
  simp

private def fiberPairToEuclid (n k : ℕ) :
    ↥((fatWedge n k)ᶜ : Set (SphereFiber n k)) ≃ₜ FiberEuclid n k where
  toFun f i := puncturedSphereHomeomorph n ⟨f.1 i, fun hi ↦ f.2 ⟨i, hi⟩⟩
  invFun y := ⟨fun i ↦ ((puncturedSphereHomeomorph n).symm (y i)).1, by
    rintro ⟨i, hi⟩
    exact ((puncturedSphereHomeomorph n).symm (y i)).2 hi⟩
  left_inv f := Subtype.ext <| funext fun i ↦
    congrArg Subtype.val ((puncturedSphereHomeomorph n).symm_apply_apply _)
  right_inv y := funext fun i ↦ (puncturedSphereHomeomorph n).apply_symm_apply (y i)
  continuous_toFun := continuous_pi fun i ↦
    (puncturedSphereHomeomorph n).continuous.comp
      (Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _)
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun i ↦
      continuous_subtype_val.comp ((puncturedSphereHomeomorph n).symm.continuous.comp
        (continuous_apply i))) _

private lemma fiberPairToEuclid_mem_compl_closedBall_iff (n k : ℕ)
    (f : ↥((fatWedge n k)ᶜ : Set (SphereFiber n k))) :
    fiberPairToEuclid n k f ∈ (Metric.closedBall (0 : FiberEuclid n k) 2)ᶜ ↔
      f.1 ∈ fiberNbhd n k 0 := by
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), not_forall, not_le, fiberNbhd,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    by_contra hle
    have hle' := (norm_puncturedSphereHomeomorph_le_two_iff n
      ⟨f.1 i, fun h ↦ f.2 ⟨i, h⟩⟩).mpr (not_lt.mp hle)
    change 2 < ‖puncturedSphereHomeomorph n ⟨f.1 i, fun h ↦ f.2 ⟨i, h⟩⟩‖ at hi
    linarith
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    by_contra hle
    have hle' : ‖puncturedSphereHomeomorph n ⟨f.1 i, fun h ↦ f.2 ⟨i, h⟩⟩‖ ≤ 2 :=
      not_lt.mp hle
    have := (norm_puncturedSphereHomeomorph_le_two_iff n
      ⟨f.1 i, fun h ↦ f.2 ⟨i, h⟩⟩).mp hle'
    linarith

private def fiberPairEuclidPairIso (n k : ℕ) :
    TopPair.interPair (X := TopCat.of (SphereFiber n k)) (fatWedge n k)ᶜ (fiberNbhd n k 0) ≅
      TopPair.ofSubset (X := TopCat.of (FiberEuclid n k))
        (Metric.closedBall (0 : FiberEuclid n k) 2)ᶜ where
  hom := TopPair.ofSubsetMap
    (TopCat.ofHom ⟨fiberPairToEuclid n k, (fiberPairToEuclid n k).continuous⟩)
    (fun f hf ↦ (fiberPairToEuclid_mem_compl_closedBall_iff n k f).mpr hf)
  inv := TopPair.ofSubsetMap
    (TopCat.ofHom ⟨(fiberPairToEuclid n k).symm, (fiberPairToEuclid n k).symm.continuous⟩)
    (fun y hy ↦ (fiberPairToEuclid_mem_compl_closedBall_iff n k
      ((fiberPairToEuclid n k).symm y)).mp (by rwa [(fiberPairToEuclid n k).apply_symm_apply]))
  hom_inv_id := TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id]
    refine (congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst _ _)
      (TopPair.ofSubsetMap_fst _ _)).trans ?_
    ext f
    exact (fiberPairToEuclid n k).symm_apply_apply f)
  inv_hom_id := TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id]
    refine (congrArg₂ (· ≫ ·) (TopPair.ofSubsetMap_fst _ _)
      (TopPair.ofSubsetMap_fst _ _)).trans ?_
    ext y
    exact (fiberPairToEuclid n k).apply_symm_apply y)

private def fiberPairHomologyIsoEuclidLocal (R : Type) [CommRing R] (n k j : ℕ) :
    (TopPair.ofSubset (X := TopCat.of (SphereFiber n k)) (fatWedge n k)).singularHomology
        (ModuleCat.of R R) j ≅
      (TopPair.ofSubset (X := TopCat.of (FiberEuclid n k))
        ({(0 : FiberEuclid n k)}ᶜ : Set (FiberEuclid n k))).singularHomology
        (ModuleCat.of R R) j := by
  have ha : (-1 : ℝ) < -1 / 2 := by norm_num
  have hab : (-1 / 2 : ℝ) < 0 := by norm_num
  have hb0 : (0 : ℝ) ≤ 0 := le_rfl
  have hb1 : (0 : ℝ) < 1 := by norm_num
  let X := TopCat.of (SphereFiber n k)
  let A := fatWedge n k
  let V₁ := fiberNbhd n k 0
  have hAV₁ : A ⊆ V₁ := fatWedge_subset_fiberNbhd n k hb1
  have hAV₁' : Set.MapsTo (𝟙 X) A V₁ := fun _ hx ↦ hAV₁ hx
  let ρX : X ⟶ X :=
    TopCat.ofHom ⟨fun f ↦ fiberDeformMap n k ha hab (1, f),
      (fiberDeformMap n k ha hab).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let HX : (TopCat.Hom.hom (𝟙 X)).Homotopy ρX.hom :=
    { toFun := fiberDeformMap n k ha hab
      continuous_toFun := (fiberDeformMap n k ha hab).continuous
      map_zero_left := fiberDeformMap_zero n k ha hab
      map_one_left := fun _ ↦ rfl }
  let i1 := TopPair.ofSubsetMap (X := X) (Y := X) (𝟙 X) hAV₁'
  have hi1 := TopPair.isIso_singularHomologyMap_ofSubsetMap_id_of_homotopy hAV₁' HX
    (fun t f hf ↦ fiberDeformMap_mem_fatWedge n k ha hab t hf)
    (fun t f hf ↦ fiberDeformMap_mem_fiberNbhd n k ha hab hb0 t hf)
    (fun f hf ↦ fiberDeformMap_one_mem_fatWedge n k ha hab hf)
    (ModuleCat.of R R) j
  have hexc := TopPair.isIso_singularHomologyMap_excisionMap_compl (X := X)
    (ModuleCat.of R R) V₁ A
    (by rw [(isClosed_fatWedge n k).closure_eq, (isOpen_fiberNbhd n k 0).interior_eq]; exact hAV₁) j
  let K : Set (FiberEuclid n k) := Metric.closedBall 0 2
  have hK0 : (0 : FiberEuclid n k) ∈ K := Metric.mem_closedBall_self (by norm_num)
  have hKsc : StarConvex ℝ (0 : FiberEuclid n k) K := (convex_closedBall 0 2).starConvex hK0
  have hKb : Bornology.IsBounded K := Metric.isBounded_closedBall
  let jK := TopPair.ofSubsetMap (𝟙 (TopCat.of (FiberEuclid n k)))
    (B := Kᶜ) (B' := ({(0 : FiberEuclid n k)}ᶜ : Set (FiberEuclid n k)))
    (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hK0))
  have hjK := isIso_singularHomologyMap_compl_of_starConvex (ModuleCat.of R R) hKsc hK0 hKb j
  exact @asIso _ _ _ _ (TopPair.singularHomologyMap i1 (ModuleCat.of R R) j) hi1 ≪≫
    (@asIso _ _ _ _ (TopPair.singularHomologyMap (TopPair.excisionMap (X := X) Aᶜ V₁)
      (ModuleCat.of R R) j) hexc).symm ≪≫
    TopPair.singularHomologyMapIso (ModuleCat.of R R) (fiberPairEuclidPairIso n k) j ≪≫
    @asIso _ _ _ _ (TopPair.singularHomologyMap jK (ModuleCat.of R R) j) hjK

/-- **Vanishing of fiber pair homology outside degree `k * n`**:
$H_j((S^n)^k, \mathrm{FW}_k(S^n); R) = 0$ for all $j \neq k n$. -/
theorem isZero_fiberPair_homology_of_ne (R : Type) [CommRing R] {n k j : ℕ} (hj : j ≠ k * n) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (SphereFiber n k))
      (fatWedge n k)).singularHomology (ModuleCat.of R R) j) := by
  have hdim : Module.finrank ℝ (FiberEuclid n k) = k * n := by
    rw [Module.finrank_pi_fintype]; simp
  exact (isZero_singularHomology_complSingleton_of_ne (ModuleCat.of R R)
    (OpenPartialHomeomorph.refl (FiberEuclid n k)) (Set.mem_univ (0 : FiberEuclid n k))
    hdim hj).of_iso (fiberPairHomologyIsoEuclidLocal R n k j)

/-- **Top-degree fiber pair homology**: $H_{kn}((S^n)^k, \mathrm{FW}_k(S^n); R) \cong R$. -/
def fiberPairTopHomologyIso (R : Type) [CommRing R] (n k : ℕ) :
    (TopPair.ofSubset (X := TopCat.of (SphereFiber n k)) (fatWedge n k)).singularHomology
        (ModuleCat.of R R) (k * n) ≅
      ModuleCat.of R R := by
  have hdim : Module.finrank ℝ (FiberEuclid n k) = k * n := by
    rw [Module.finrank_pi_fintype]; simp
  exact fiberPairHomologyIsoEuclidLocal R n k (k * n) ≪≫
    eqToIso (by rw [hdim]) ≪≫
    singularHomologyComplSingletonFinrankIso (ModuleCat.of R R)
      (OpenPartialHomeomorph.refl (FiberEuclid n k)) (Set.mem_univ (0 : FiberEuclid n k))

private lemma fiberEuclidPermCLM_mapsTo_compl_zero (n k : ℕ) (g : Equiv.Perm (Fin k)) :
    Set.MapsTo (fiberEuclidPermCLM n k g)
      ({(0 : FiberEuclid n k)}ᶜ : Set (FiberEuclid n k))
      ({(0 : FiberEuclid n k)}ᶜ : Set (FiberEuclid n k)) := by
  intro y hy h0
  apply hy
  funext i
  have := congrFun h0 (g i)
  simpa [fiberEuclidPermCLM] using this

private lemma fiberPairHomologyIsoEuclidLocal_naturality (R : Type) [CommRing R] (n k j : ℕ)
    (g : Equiv.Perm (Fin k)) :
    let gTop : TopCat.of (SphereFiber n k) ⟶ TopCat.of (SphereFiber n k) :=
      TopCat.ofHom ⟨fun f ↦ g • f, continuous_const_smul g⟩
    let gA := TopPair.ofSubsetMap gTop (B := fatWedge n k) (B' := fatWedge n k)
      (fun _ hf ↦ (smul_mem_fatWedge_iff g).mpr hf)
    let gE : TopCat.of (FiberEuclid n k) ⟶ TopCat.of (FiberEuclid n k) :=
      TopCat.ofHom (fiberEuclidPermCLM n k g : C(FiberEuclid n k, FiberEuclid n k))
    let gEpair := TopPair.ofSubsetMap gE (fiberEuclidPermCLM_mapsTo_compl_zero n k g)
    TopPair.singularHomologyMap gA (ModuleCat.of R R) j ≫
        (fiberPairHomologyIsoEuclidLocal R n k j).hom =
      (fiberPairHomologyIsoEuclidLocal R n k j).hom ≫
        TopPair.singularHomologyMap gEpair (ModuleCat.of R R) j := by
  intro gTop gA gE gEpair
  let X := TopCat.of (SphereFiber n k)
  let V₁ := fiberNbhd n k 0
  have hAV₁ : fatWedge n k ⊆ V₁ := fatWedge_subset_fiberNbhd n k (by norm_num)
  let K : Set (FiberEuclid n k) := Metric.closedBall 0 2
  have hK0 : (0 : FiberEuclid n k) ∈ K := Metric.mem_closedBall_self (by norm_num)
  let gV := TopPair.ofSubsetMap gTop (B := V₁) (B' := V₁)
    (fun _ hf ↦ (smul_mem_fiberNbhd_iff g).mpr hf)
  let gCompl := TopPair.interPairMap (X := X) (Y := X) (A := (fatWedge n k)ᶜ) (B := V₁)
    (A' := (fatWedge n k)ᶜ) (B' := V₁) gTop
    (fun _ hf ↦ mt (smul_mem_fatWedge_iff g).mp hf)
    (fun _ hf ↦ (smul_mem_fiberNbhd_iff g).mpr hf)
  let gEK := TopPair.ofSubsetMap gE (B := Kᶜ) (B' := Kᶜ) (fun y hy hmem ↦ hy <| by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)] at hmem ⊢
    intro i
    simpa [gE, fiberEuclidPermCLM] using hmem (g i))
  let i1 := TopPair.ofSubsetMap (X := X) (Y := X) (𝟙 X) (fun _ hx ↦ hAV₁ hx)
  let exc := TopPair.excisionMap (X := X) (fatWedge n k)ᶜ V₁
  let jK := TopPair.ofSubsetMap (𝟙 (TopCat.of (FiberEuclid n k)))
    (B := Kᶜ) (B' := ({(0 : FiberEuclid n k)}ᶜ : Set (FiberEuclid n k)))
    (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hK0))
  have hc1 : gA ≫ i1 = i1 ≫ gV := TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    have h1 : TopPair.Hom.fst gA = gTop := TopPair.ofSubsetMap_fst _ _
    have h2 : TopPair.Hom.fst i1 = 𝟙 X := TopPair.ofSubsetMap_fst _ _
    have h3 : TopPair.Hom.fst gV = gTop := TopPair.ofSubsetMap_fst _ _
    rw [h1, h2, h3]
    exact (Category.comp_id gTop).trans (Category.id_comp gTop).symm)
  have hc2 : gCompl ≫ exc = exc ≫ gV := TopPair.interPairMap_comp_excisionMap gTop _ _
  have hc3 : gCompl ≫ (fiberPairEuclidPairIso n k).hom =
      (fiberPairEuclidPairIso n k).hom ≫ gEK := TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    have h1 : TopPair.Hom.fst gEK = gE := TopPair.ofSubsetMap_fst _ _
    have h2 : TopPair.Hom.fst (fiberPairEuclidPairIso n k).hom =
        TopCat.ofHom ⟨fiberPairToEuclid n k, (fiberPairToEuclid n k).continuous⟩ :=
      TopPair.ofSubsetMap_fst _ _
    rw [h1, h2]
    refine TopCat.ext fun f ↦ funext fun i ↦ ?_
    change fiberPairToEuclid n k ((TopPair.Hom.fst gCompl) f) i =
      fiberEuclidPermCLM n k g (fiberPairToEuclid n k f) i
    dsimp only [fiberPairToEuclid, fiberEuclidPermCLM, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk, ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    apply Subtype.ext
    have hval := TopPair.interPairMap_fst_apply (A := (fatWedge n k)ᶜ) (A' := (fatWedge n k)ᶜ)
      (B := V₁) (B' := V₁) gTop
      (fun _ hf ↦ mt (smul_mem_fatWedge_iff g).mp hf)
      (fun _ hf ↦ (smul_mem_fiberNbhd_iff g).mpr hf) f
    exact congrFun hval i)
  have hc4 : gEK ≫ jK = jK ≫ gEpair := TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    have h1 : TopPair.Hom.fst gEK = gE := TopPair.ofSubsetMap_fst _ _
    have h2 : TopPair.Hom.fst jK = 𝟙 (TopCat.of (FiberEuclid n k)) := TopPair.ofSubsetMap_fst _ _
    have h3 : TopPair.Hom.fst gEpair = gE := TopPair.ofSubsetMap_fst _ _
    rw [h1, h2, h3]
    exact (Category.comp_id gE).trans (Category.id_comp gE).symm)
  have hm1 := congrArg (fun φ ↦ TopPair.singularHomologyMap φ (ModuleCat.of R R) j) hc1
  have hm2 := congrArg (fun φ ↦ TopPair.singularHomologyMap φ (ModuleCat.of R R) j) hc2
  have hm3 := congrArg (fun φ ↦ TopPair.singularHomologyMap φ (ModuleCat.of R R) j) hc3
  have hm4 := congrArg (fun φ ↦ TopPair.singularHomologyMap φ (ModuleCat.of R R) j) hc4
  simp only [TopPair.singularHomologyMap_comp] at hm1 hm2 hm3 hm4
  have hexc := TopPair.isIso_singularHomologyMap_excisionMap_compl (X := X)
    (ModuleCat.of R R) V₁ (fatWedge n k)
    (by rw [(isClosed_fatWedge n k).closure_eq, (isOpen_fiberNbhd n k 0).interior_eq]; exact hAV₁) j
  let eExc := @asIso _ _ _ _ (TopPair.singularHomologyMap exc (ModuleCat.of R R) j) hexc
  dsimp only [fiberPairHomologyIsoEuclidLocal]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    TopPair.singularHomologyMapIso_hom, Category.assoc]
  rw [reassoc_of% hm1]
  have hm2' : TopPair.singularHomologyMap gV (ModuleCat.of R R) j ≫ eExc.inv =
      eExc.inv ≫ TopPair.singularHomologyMap gCompl (ModuleCat.of R R) j := by
    rw [Iso.comp_inv_eq eExc, Category.assoc]
    change TopPair.singularHomologyMap gV (ModuleCat.of R R) j =
      eExc.inv ≫ TopPair.singularHomologyMap gCompl (ModuleCat.of R R) j ≫
        TopPair.singularHomologyMap exc (ModuleCat.of R R) j
    rw [hm2]
    change TopPair.singularHomologyMap gV (ModuleCat.of R R) j =
      eExc.inv ≫ eExc.hom ≫ TopPair.singularHomologyMap gV (ModuleCat.of R R) j
    rw [eExc.inv_hom_id_assoc]
  change _ ≫ _ ≫ eExc.inv ≫ _ = _ ≫ eExc.inv ≫ _
  rw [reassoc_of% hm2', reassoc_of% hm3, hm4]

/-- **Sign-power permutation action on fiber pair homology**: every `g : Equiv.Perm (Fin k)` acts
on $H_{kn}((S^n)^k, \mathrm{FW}_k(S^n); R)$ by scalar multiplication by $\mathrm{sgn}(g)^n$. -/
theorem fiberPair_topHomology_perm_action (R : Type) [CommRing R] (n k : ℕ)
    (g : Equiv.Perm (Fin k)) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap
          (X := TopCat.of (SphereFiber n k)) (Y := TopCat.of (SphereFiber n k))
          (TopCat.ofHom ⟨fun f ↦ g • f, continuous_const_smul g⟩)
          (fun _ hf ↦ (smul_mem_fatWedge_iff g).mpr hf))
        (ModuleCat.of R R) (k * n) =
      (((Equiv.Perm.sign g : ℤ) : R) ^ n) •
        𝟙 ((TopPair.ofSubset (X := TopCat.of (SphereFiber n k)) (fatWedge n k)).singularHomology
          (ModuleCat.of R R) (k * n)) := by
  let gE : TopCat.of (FiberEuclid n k) ⟶ TopCat.of (FiberEuclid n k) :=
    TopCat.ofHom (fiberEuclidPermCLM n k g : C(FiberEuclid n k, FiberEuclid n k))
  let gEpair := TopPair.ofSubsetMap gE (fiberEuclidPermCLM_mapsTo_compl_zero n k g)
  have hinter := fiberPairHomologyIsoEuclidLocal_naturality R n k (k * n) g
  have hEact := singularHomologyMap_continuousLinearMap_compl_zero (ModuleCat.of R R)
    (fiberEuclidPermCLM n k g) (fiberEuclidPermCLM_mapsTo_compl_zero n k g) (k * n)
  have hsign_eq : (SignType.sign (fiberEuclidPermCLM n k g).det : ℤ) =
      (Equiv.Perm.sign g : ℤ) ^ n := by
    rw [det_fiberEuclidPermCLM]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
    · simp [h]
    · rw [h]
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 : (((-1 : ℤˣ) : ℤ) : ℝ) ^ (m + m) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        have h2 : (((-1 : ℤˣ) : ℤ)) ^ (m + m) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [h1, h2]; simp
      · have h1 : (((-1 : ℤˣ) : ℤ) : ℝ) ^ (2 * m + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        have h2 : (((-1 : ℤˣ) : ℤ)) ^ (2 * m + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        rw [h1, h2]; simp
  rw [hsign_eq] at hEact
  have hact_R : TopPair.singularHomologyMap gEpair (ModuleCat.of R R) (k * n) =
      (((Equiv.Perm.sign g : ℤ) : R) ^ n) • 𝟙 _ := by
    rw [hEact, ← Int.cast_pow, ← Int.cast_smul_eq_zsmul R]
  dsimp only at hinter
  rw [hact_R] at hinter
  have hinter' := congrArg (· ≫ (fiberPairHomologyIsoEuclidLocal R n k (k * n)).inv) hinter
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Linear.comp_smul,
    Linear.smul_comp] at hinter'
  exact hinter'

end PaperLib.AlgebraicTopology.LabeledConfigThom

end
